#include <algorithm>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = std::int64_t;
using i128 = __int128_t;

static std::string i128_string(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    if (neg) x = -x;
    std::string s;
    while (x) { s.push_back(char('0' + int(x % 10))); x /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static std::vector<i64> integers(const std::string &line, const std::string &where) {
    std::vector<i64> out;
    const char *p = line.data(), *end = p + line.size();
    while (p != end) {
        while (p != end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p == end) break;
        i64 value = 0;
        auto r = std::from_chars(p, end, value);
        if (r.ec != std::errc() || r.ptr == p)
            throw std::runtime_error(where + ": malformed integer token");
        out.push_back(value);
        p = r.ptr;
        if (p != end && *p != ' ' && *p != '\t' && *p != '\r')
            throw std::runtime_error(where + ": non-whitespace after integer");
    }
    return out;
}

struct AssignmentRow { int spike, resource, slot, relay; };
struct Assignment {
    int bound = 0;
    std::vector<AssignmentRow> rows;
};

static Assignment read_assignment(const std::string &path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open assignment");
    std::string line;
    if (!std::getline(in, line)) throw std::runtime_error("assignment missing header");
    std::istringstream hs(line);
    std::string tag, extra;
    i64 bound64;
    if (!(hs >> tag >> bound64) || tag != "N" || (hs >> extra) || bound64 < 2 ||
        bound64 > 1000000)
        throw std::runtime_error("assignment malformed N header");
    if (!std::getline(in, line) || line.empty() || line[0] != '#')
        throw std::runtime_error("assignment missing comment line");
    Assignment a;
    a.bound = int(bound64);
    std::size_t lineno = 2;
    while (std::getline(in, line)) {
        ++lineno;
        if (line.empty()) throw std::runtime_error("assignment blank row at line " + std::to_string(lineno));
        auto x = integers(line, "assignment line " + std::to_string(lineno));
        if (x.size() != 4) throw std::runtime_error("assignment row arity at line " + std::to_string(lineno));
        for (i64 y : x) if (y < std::numeric_limits<int>::min() || y > std::numeric_limits<int>::max())
            throw std::runtime_error("assignment integer out of range at line " + std::to_string(lineno));
        a.rows.push_back({int(x[0]), int(x[1]), int(x[2]), int(x[3])});
    }
    if (!in.eof()) throw std::runtime_error("assignment read failure");
    return a;
}

struct Terrain {
    std::vector<int> height;
    std::vector<std::size_t> offset;
    std::vector<int> fan;

    bool member(int n, int j) const {
        return std::binary_search(fan.begin() + offset[n-1], fan.begin() + offset[n], j);
    }
};

static Terrain read_terrain(const std::string &path, int required_bound, int expected_rows) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open terrain");
    Terrain t;
    t.height.push_back(0); // unused index zero
    t.offset.push_back(0);
    std::string line;
    int expected_n = 1;
    while (std::getline(in, line)) {
        auto x = integers(line, "terrain line " + std::to_string(expected_n));
        if (x.size() < 2 || x[0] != expected_n)
            throw std::runtime_error("terrain nonsequential/malformed header at line " + std::to_string(expected_n));
        i64 h = x[1];
        if (h < 0 || h >= expected_n || h > std::numeric_limits<int>::max())
            throw std::runtime_error("terrain height out of range at n=" + std::to_string(expected_n));
        if (x.size() != std::size_t(h) + 2)
            throw std::runtime_error("terrain fan cardinality mismatch at n=" + std::to_string(expected_n));
        int prior = 0;
        for (std::size_t z = 2; z < x.size(); ++z) {
            if (x[z] < 1 || x[z] >= expected_n || x[z] <= prior || x[z] > std::numeric_limits<int>::max())
                throw std::runtime_error("terrain fan identifier invalid at n=" + std::to_string(expected_n));
            prior = int(x[z]);
            t.fan.push_back(prior);
        }
        t.height.push_back(int(h));
        t.offset.push_back(t.fan.size());
        ++expected_n;
    }
    if (!in.eof()) throw std::runtime_error("terrain read failure");
    int rows = expected_n - 1;
    if (rows != expected_rows)
        throw std::runtime_error("terrain length " + std::to_string(rows) + " != expected " + std::to_string(expected_rows));
    if (required_bound > rows) throw std::runtime_error("assignment horizon exceeds terrain");
    if (t.height[1] != 0) throw std::runtime_error("terrain root height is not zero");
    return t;
}

struct GeometryStats {
    std::uint64_t edges = 0, comparisons = 0, ties = 0;
    int first_tie_j = 0, first_tie_k = 0, first_tie_n = 0;
    i128 max_side = 0;
    int max_j = 0, max_k = 0, max_n = 0;
    char max_which = '?';
};

static void check_edge_literal(const Terrain &t, int j, int n, GeometryStats &s) {
    ++s.edges;
    for (int k = j + 1; k < n; ++k) {
        i128 lhs = i128(n - j) * t.height[k];
        i128 rhs = i128(n - k) * t.height[j] + i128(k - j) * t.height[n];
        ++s.comparisons;
        if (lhs > s.max_side) { s.max_side=lhs; s.max_j=j; s.max_k=k; s.max_n=n; s.max_which='L'; }
        if (rhs > s.max_side) { s.max_side=rhs; s.max_j=j; s.max_k=k; s.max_n=n; s.max_which='R'; }
        if (lhs == rhs) {
            ++s.ties;
            if (s.first_tie_n == 0) { s.first_tie_j=j; s.first_tie_k=k; s.first_tie_n=n; }
        }
        if (lhs > rhs) {
            throw std::runtime_error("literal geometry failure edge " + std::to_string(j) + "->" +
                std::to_string(n) + " at k=" + std::to_string(k) + " lhs=" + i128_string(lhs) +
                " rhs=" + i128_string(rhs));
        }
    }
}

struct CheckStats {
    i64 demand = 0, capacity = 0;
    std::uint64_t direct = 0, relayed = 0;
    std::size_t unique_edges = 0;
    GeometryStats geometry;
};

static CheckStats check(const Terrain &t, const Assignment &a) {
    const int N = a.bound;
    CheckStats out;
    std::vector<int> assigned(N+1, 0);
    std::vector<unsigned char> used_slots(N+1, 0);
    std::vector<std::uint64_t> edges;
    edges.reserve(a.rows.size() * 2);

    for (int n=2; n<=N; ++n) {
        if (t.height[n] > 3) out.demand += t.height[n] - 3;
        if (t.height[n] < 3) out.capacity += 3 - t.height[n];
    }
    for (std::size_t z=0; z<a.rows.size(); ++z) {
        const auto &r = a.rows[z];
        std::string where = "assignment data row " + std::to_string(z+1);
        if (r.spike < 2 || r.spike > N || t.height[r.spike] <= 3)
            throw std::runtime_error(where + ": invalid spike");
        if (r.resource < 2 || r.resource >= r.spike || t.height[r.resource] >= 3)
            throw std::runtime_error(where + ": invalid/root/nonhistorical resource");
        int cap = 3 - t.height[r.resource];
        if (r.slot < 0 || r.slot >= cap)
            throw std::runtime_error(where + ": slot outside physical capacity");
        unsigned char bit = static_cast<unsigned char>(1u << r.slot);
        if (used_slots[r.resource] & bit)
            throw std::runtime_error(where + ": duplicate global resource slot");
        used_slots[r.resource] |= bit;
        ++assigned[r.spike];
        auto add_edge = [&](int j, int n) { edges.push_back((std::uint64_t(std::uint32_t(j)) << 32) | std::uint32_t(n)); };
        if (r.relay == 0) {
            ++out.direct;
            if (!t.member(r.spike, r.resource))
                throw std::runtime_error(where + ": direct resource absent from supplied fan");
            add_edge(r.resource, r.spike);
        } else {
            ++out.relayed;
            if (r.relay < 2 || r.relay >= r.spike || r.resource >= r.relay)
                throw std::runtime_error(where + ": invalid/root/nonchronological relay");
            if (!t.member(r.spike, r.relay) || !t.member(r.relay, r.resource))
                throw std::runtime_error(where + ": relay path absent from supplied fans");
            add_edge(r.resource, r.relay);
            add_edge(r.relay, r.spike);
        }
    }
    if (i64(a.rows.size()) != out.demand)
        throw std::runtime_error("assignment row total does not equal independently derived demand");
    for (int n=2; n<=N; ++n) {
        int need = std::max(0, t.height[n]-3);
        if (assigned[n] != need)
            throw std::runtime_error("demand saturation failure at spike " + std::to_string(n) +
                " assigned=" + std::to_string(assigned[n]) + " need=" + std::to_string(need));
    }
    std::sort(edges.begin(), edges.end());
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
    out.unique_edges = edges.size();
    for (std::uint64_t key : edges) {
        int j = int(key >> 32), n = int(key & 0xffffffffu);
        check_edge_literal(t, j, n, out.geometry);
    }
    return out;
}

int main(int argc, char **argv) {
    auto start = std::chrono::steady_clock::now();
    try {
        if (argc != 3 && argc != 4) throw std::runtime_error("usage: checker TERRAIN ASSIGNMENT [EXPECTED_ROWS=1000000]");
        int expected_rows = argc == 4 ? std::stoi(argv[3]) : 1000000;
        if (expected_rows < 1 || expected_rows > 1000000) throw std::runtime_error("expected rows outside audited range");
        Assignment a = read_assignment(argv[2]);
        Terrain t = read_terrain(argv[1], a.bound, expected_rows);
        CheckStats s = check(t, a);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout << "PASS assignment_and_literal_geometry\n"
                  << "N " << a.bound << " terrain_rows " << expected_rows << " rows " << a.rows.size()
                  << " demand " << s.demand << " capacity " << s.capacity << "\n"
                  << "direct " << s.direct << " relayed " << s.relayed
                  << " unique_edges " << s.unique_edges << " comparisons " << s.geometry.comparisons
                  << " ties " << s.geometry.ties << "\n"
                  << "max_side " << i128_string(s.geometry.max_side) << " side " << s.geometry.max_which
                  << " at_edge " << s.geometry.max_j << "->" << s.geometry.max_n
                  << " k " << s.geometry.max_k << "\n";
        if (s.geometry.first_tie_n)
            std::cout << "first_tie edge " << s.geometry.first_tie_j << "->" << s.geometry.first_tie_n
                      << " k " << s.geometry.first_tie_k << "\n";
        else std::cout << "first_tie none\n";
        std::cout << "elapsed_seconds " << sec << "\n";
        return 0;
    } catch (const std::exception &e) {
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cerr << "FAIL " << e.what() << "\nelapsed_seconds " << sec << "\n";
        return 2;
    }
}
