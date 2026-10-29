// Structurally independent canonical generator/checker for the city-visibility sequence.
// It deliberately does not include, call, or reproduce the supplied hull/tree code.
// For endpoint (n,h), reverse scanning uses weak records of
//     (a[j]-h)/(n-j),
// compared by exact signed integer cross-products.  With N<=100000,
// |a[j]-h|<=N-1 and denominators<=N-1, so each product has absolute
// value < N^2 <= 1e10 and signed int64_t is ample.  The literal checker
// nevertheless uses signed __int128 for the original three-term predicate.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using i64 = std::int64_t;
using i128 = __int128_t;

struct ScanResult {
    i64 count = 0;
    std::vector<int> ascending;
};

// Exact direct reverse-slope record scan.  Equality is intentionally visible.
static ScanResult reverse_records(const std::vector<int>& a, int n, int h,
                                  bool save) {
    ScanResult z;
    if (n <= 1) return z;
    int record_j = n - 1;
    i64 record_num = i64(a[record_j]) - h;
    i64 record_den = 1;
    z.count = 1;
    if (save) z.ascending.push_back(record_j);
    for (int j = n - 2; j >= 1; --j) {
        const i64 num = i64(a[j]) - h;
        const i64 den = n - j;
        // num/den >= record_num/record_den; denominators are positive.
        if (num * record_den >= record_num * den) {
            ++z.count;
            record_j = j;
            record_num = num;
            record_den = den;
            if (save) z.ascending.push_back(j);
        }
    }
    if (save) std::reverse(z.ascending.begin(), z.ascending.end());
    return z;
}

struct LiteralStats {
    std::uint64_t endpoints = 0;
    std::uint64_t heights = 0;
    std::uint64_t source_tests = 0;
    std::uint64_t intermediate_comparisons = 0;
    std::uint64_t empty_intermediate_ranges = 0;
    std::uint64_t equality_comparisons = 0;
    std::uint64_t visible_sources_with_a_tie = 0;
    std::uint64_t selected_equalities = 0;
    std::uint64_t excluded_smaller_trials = 0;
    std::vector<std::tuple<int,int,int,int>> weak_tie_examples; // n,h,j,k
};

// Literal original all-j/all-k predicate.  No early exit: every quantified
// intermediate comparison is executed, including comparisons after a failure.
static std::vector<int> literal_visible(const std::vector<int>& a, int n, int h,
                                        LiteralStats& s) {
    std::vector<int> visible;
    ++s.heights;
    for (int j = 1; j < n; ++j) {
        ++s.source_tests;
        bool ok = true;
        bool has_tie = false;
        if (j + 1 == n) ++s.empty_intermediate_ranges;
        for (int k = j + 1; k < n; ++k) {
            ++s.intermediate_comparisons;
            const i128 lhs = i128(n - j) * a[k];
            const i128 rhs = i128(n - k) * a[j] + i128(k - j) * h;
            if (lhs > rhs) ok = false;
            if (lhs == rhs) {
                ++s.equality_comparisons;
                has_tie = true;
            }
        }
        if (ok) {
            visible.push_back(j);
            if (has_tie) {
                ++s.visible_sources_with_a_tie;
                if (s.weak_tie_examples.size() < 40) {
                    for (int k = j + 1; k < n && s.weak_tie_examples.size() < 40; ++k) {
                        const i128 lhs = i128(n - j) * a[k];
                        const i128 rhs = i128(n - k) * a[j] + i128(k - j) * h;
                        if (lhs == rhs) s.weak_tie_examples.emplace_back(n,h,j,k);
                    }
                }
            }
        }
    }
    return visible;
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: N literal_N output.tsv summary.txt\n";
        return 2;
    }
    const int N = std::stoi(argv[1]);
    const int literal_N = std::stoi(argv[2]);
    if (N < 1 || N > 100000 || literal_N < 1 || literal_N > N) {
        std::cerr << "require 1<=literal_N<=N<=100000\n";
        return 2;
    }
    std::ofstream out(argv[3]);
    std::ofstream summary(argv[4]);
    if (!out || !summary) {
        std::cerr << "cannot open output\n";
        return 2;
    }

    const auto start = std::chrono::steady_clock::now();
    std::vector<int> a(1, 0); // index 0 unused
    LiteralStats ls;
    std::uint64_t visibility_queries = 0;
    std::uint64_t scanned_sources = 0;
    std::uint64_t fixed_point_updates = 0;
    int max_iterations = 0;
    int max_height = 0;
    i128 sum = 0;

    for (int n = 1; n <= N; ++n) {
        int h = 0;
        int iterations = 0;
        while (true) {
            ScanResult q = reverse_records(a, n, h, false);
            ++visibility_queries;
            scanned_sources += std::uint64_t(n - 1);
            ++iterations;
            if (q.count == h) break;
            // The mathematical invariant is v_n(h)>=h.  A violation is fatal.
            if (q.count < h || q.count > n - 1) {
                std::cerr << "fixed-point invariant failure n=" << n
                          << " h=" << h << " v=" << q.count << "\n";
                return 3;
            }
            h = int(q.count);
            ++fixed_point_updates;
            if (iterations > n) {
                std::cerr << "termination bound failure n=" << n << "\n";
                return 3;
            }
        }
        max_iterations = std::max(max_iterations, iterations);

        ScanResult selected = reverse_records(a, n, h, true);
        scanned_sources += std::uint64_t(n - 1);
        if (selected.count != h || int(selected.ascending.size()) != h) {
            std::cerr << "selected equality failure n=" << n << " h=" << h << "\n";
            return 4;
        }
        for (std::size_t q = 0; q < selected.ascending.size(); ++q) {
            int j = selected.ascending[q];
            if (j < 1 || j >= n || (q && selected.ascending[q-1] >= j)) {
                std::cerr << "fan schema failure n=" << n << "\n";
                return 4;
            }
        }

        // Complete literal coverage of every h=0,...,a_n on the requested prefix.
        // This separately proves selected equality and excludes each smaller trial.
        if (n <= literal_N) {
            ++ls.endpoints;
            for (int trial = 0; trial <= h; ++trial) {
                const std::vector<int> lit = literal_visible(a, n, trial, ls);
                const ScanResult rec = reverse_records(a, n, trial, true);
                if (lit != rec.ascending) {
                    std::cerr << "literal/reverse mismatch n=" << n
                              << " h=" << trial << " literal_count=" << lit.size()
                              << " reverse_count=" << rec.count << "\n";
                    return 5;
                }
                if (trial == h) {
                    if (int(lit.size()) != h) {
                        std::cerr << "literal selected equality failure n=" << n << "\n";
                        return 5;
                    }
                    ++ls.selected_equalities;
                } else {
                    if (int(lit.size()) == trial) {
                        std::cerr << "smaller root not excluded n=" << n
                                  << " trial=" << trial << " selected=" << h << "\n";
                        return 5;
                    }
                    ++ls.excluded_smaller_trials;
                }
            }
        }

        out << n << ' ' << h;
        for (int j : selected.ascending) out << ' ' << j;
        out << '\n';
        if (!out) {
            std::cerr << "output write failure n=" << n << "\n";
            return 6;
        }
        a.push_back(h);
        sum += h;
        max_height = std::max(max_height, h);
        if (n % 5000 == 0 || n == N) {
            const double sec = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - start).count();
            std::cerr << "progress n=" << n << " seconds=" << std::setprecision(8)
                      << sec << " queries=" << visibility_queries << "\n";
        }
    }
    out.close();
    if (!out) return 6;
    const double sec = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - start).count();

    auto print128 = [](i128 x) {
        if (x == 0) return std::string("0");
        std::string r;
        while (x > 0) { r.push_back(char('0' + x % 10)); x /= 10; }
        std::reverse(r.begin(), r.end());
        return r;
    };
    summary << "status PASS\n"
            << "algorithm independent_linear_reverse_slope_weak_record_scan\n"
            << "N " << N << "\n"
            << "literal_original_predicate_endpoint_range 1 " << literal_N << "\n"
            << "literal_trial_domain_each_endpoint 0_through_selected_height_inclusive\n"
            << "literal_all_quantified_intermediate_comparisons_executed YES\n"
            << "selected_value_equality_all_literal_endpoints PASS " << ls.selected_equalities << "\n"
            << "every_smaller_trial_excluded PASS " << ls.excluded_smaller_trials << "\n"
            << "literal_reverse_full_fan_equality_all_trials PASS\n"
            << "literal_endpoints " << ls.endpoints << "\n"
            << "literal_heights " << ls.heights << "\n"
            << "literal_source_tests " << ls.source_tests << "\n"
            << "literal_intermediate_comparisons " << ls.intermediate_comparisons << "\n"
            << "literal_empty_intermediate_ranges " << ls.empty_intermediate_ranges << "\n"
            << "literal_equality_comparisons " << ls.equality_comparisons << "\n"
            << "literal_visible_sources_with_a_tie " << ls.visible_sources_with_a_tie << "\n"
            << "weak_tie_semantics equality_is_visible\n"
            << "weak_tie_examples_format n h visible_j intermediate_k\n";
    for (auto [n,h,j,k] : ls.weak_tie_examples)
        summary << "weak_tie_example " << n << ' ' << h << ' ' << j << ' ' << k << "\n";
    summary << "sum " << print128(sum) << "\n"
            << "max_height " << max_height << "\n"
            << "visibility_queries_excluding_saved_fan_scans " << visibility_queries << "\n"
            << "fixed_point_updates " << fixed_point_updates << "\n"
            << "max_fixed_point_query_iterations " << max_iterations << "\n"
            << "total_sources_scanned_including_saved_fan_scans " << scanned_sources << "\n"
            << "elapsed_seconds " << std::setprecision(12) << sec << "\n";
    summary.close();
    if (!summary) return 6;
    std::cout << "PASS N=" << N << " literal_N=" << literal_N
              << " sum=" << print128(sum) << " max_height=" << max_height
              << " seconds=" << std::setprecision(9) << sec << "\n";
    return 0;
}
