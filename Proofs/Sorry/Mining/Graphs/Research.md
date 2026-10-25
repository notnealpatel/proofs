# Graphs mining, round 1: source graph and reproducibility

## Selected seed and primary source

* **A297557**, <https://oeis.org/A297557/internal>, retrieved successfully (HTTP 200). Its name is “Number of maximum independent vertex sets in the n-triangular grid graph”; offset `0,2`. Its formula comment attributes to Andrew Howroyd (2018-01-01): `a(n) = a(n-3)` for `n >= 12`. The entry links directly to Machacek's paper. The paper's degree parameter `d` agrees with this entry's index, starting `1,3,1,1,1,27,2,28,32,1,27,27,...`.
* **John Machacek, Unique maximum independent sets in graphs on monomials of a fixed degree**, <https://arxiv.org/abs/2010.11112v2>, v2, 2021-03-14 (v1 2020-10-21). DOI <https://doi.org/10.1016/j.procs.2021.11.036>; OpenAlex `W3094248273`. The arXiv landing page says a shortened version was accepted to XI LAGOS 2021; this inventory concerns the **arXiv v2 text**, not a claim that all versions are identical.
* Retrieved directly using `tool_arxiv` once its known identifier was available. Full source `main.tex`, 767 lines, SHA256 `62a96860ebab941c105754ef33d5c8be8f54fcfbf97990b5fe1a818548037c3f`. Source downloads are not committed. See `SourceInventory.md` for the complete read and locations.

## Discovery and actual indexed edges

OpenAlex topical search `OEIS conjecture graph independent sets maximal independent sets` returned five works. It led to `W3094248273`, whose typed retrieval references included `arxiv:2010.11112`, and also to `W4403170989` (arXiv:2311.15334). The latter was fetched and **screened only**, not selected; its full inventory is outside this batch. No claims of exhaustive topical discovery or complete reading of that second paper are made.

For the selected paper the OpenAlex references call returned the **first five valid distinct indexed references** of an advisory count of 15, in provider order, with `truncated=true`:

1. `W170212537`, DOI `10.4169/college.math.j.44.4.307`, *Domination and Independence on a Triangular Honeycomb Chessboard*.
2. `W1495488601`, arXiv `1109.5847`, *Revisiting the spreading and covering numbers*.
3. `W1995459638`, DOI `10.1016/0012-365x(78)90105-x`, *On domination and independent domination numbers of a graph*.
4. `W1997787124`, DOI `10.1002/jgt.3190030306`, *Graph-theoretic parameters concerning domination, independence, and irredundance*.
5. `W2003036858`, DOI `10.1081/agb-100107953`, *Computing the spreading and covering numbers*.

The citers call (limit five, newest first) returned one indexed citing work: `W4415018229`, DOI `10.1007/s13370-025-01381-y`, *The rainbow connected number of several infinite graph families* (2025). This is an **indexed citation edge only**; its primary text was not selected or read, and no theorem or conjecture is inferred from its title or abstract. These five-neighbor reference/citer queries are nonexhaustive literature traversal. Indexed citation coverage is not proof of absence of subsequent resolutions.

## Conventions and boundaries

The graph has nonnegative exponent tuples summing exactly to `d`; this faithfully encodes monomials independently of the underlying coefficient field. Variable names are labeled. Adjacency is degree of least common multiple `d+1`, equivalently Manhattan distance two. This is a finite simple undirected loopless graph. Maximum independent **vertex subsets** are counted separately, not as automorphism or isomorphism classes. Maximum cardinality is not mere inclusion maximality. Domination uses the closed-neighborhood convention (vertices in the dominating set dominate themselves). Independent domination minimizes among independent dominating sets; it is not the independence number.

Natural-number degree includes zero. The principal conjectures restrict `n >= 1`; order-zero conventions are not used to evade them. Eventual `n`-periodicity means equality after shift `n`, not that `n` is the least period. The historical Wagon formula is restricted to `d >= 14`, so its numerator is nonnegative there; any use of natural subtraction/division must respect that bound.

## Tools

`leandoc` and `sagedoc` are installed. Focused `leandoc SimpleGraph.IsIndepSet` returned the real signature and source (`Mathlib/Combinatorics/SimpleGraph/Clique.lean:845`); `leandoc SimpleGraph` returned the symmetric irreflexive relation structure. Concept search was extremely verbose, so subsequent API work uses focused exact lookups and compiler probes. `leandoc --help` is treated as an exact identifier miss, not a CLI diagnostic or evidence of tool unavailability. `SAGEDOC_PYTHON` was initially unset; `SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Graph` returns an exact JSON envelope with the Graph constructor and its full documentation. Computation details and actual interpreter identity are recorded separately.

Lean toolchain is `leanprover/lean4:v4.33.0-rc1`; project `lakefile.toml` already disables `autoImplicit`. New modules also set `autoImplicit false` explicitly. No build umbrella or root configuration changes belong to this batch.
