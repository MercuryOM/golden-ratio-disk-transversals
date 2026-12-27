# Sharp golden-ratio bound for disjoint congruent disks

**MercuryOM · v1.1 · Lean 4 proof**

For a finite pairwise disjoint family of congruent closed disks of positive radius, if every triple admits a line transversal, dilation about the centres by **(1 + √5)/2** suffices. A five-disk example shows sharpness. See Result.lean. The unrestricted overlapping case remains outside this theorem.

For diameter one the equivalent width of a strip meeting the original disks is (√5 − 1)/2, as in the question attributed to Eckhoff in [Heppes, p. 464](https://link.springer.com/content/pdf/10.1007/s00454-005-1181-3.pdf#page=2). A strip of width w meeting the disks corresponds to a centre strip of width w + 1. The auxiliary infinite-family bound is used only to exclude equality. Hadwiger already gives a stronger result for infinite disjoint families.

## Formal verification

[Proof directory](Lean-v1.1/) · 99 Lean files. The Lean sources match the audited snapshot byte for byte. The Windows build helper defaults to a local package directory. For replay use Windows, elan with the pinned toolchain, Python 3 with assertions enabled, and PowerShell from this directory:

    cd Lean-v1.1
    lake update
    lake exe cache get
    $env:GOLD_PACKAGES = (Resolve-Path .lake/packages).Path
    python -X utf8 -B reproduce.py

The project audit rebuilt local modules against cached mathlib, examined theorem statements and axiom dependencies, and replayed exports with leanchecker, con-leche and con-ron. Only the standard axioms propext, Classical.choice and Quot.sound were allowed. The bundled driver does not necessarily run every independent check. The audit does not establish novelty or constitute peer review.

AI systems assisted research, proof writing, implementation and checking. Original work © MercuryOM. All rights reserved. Third-party dependencies retain their own terms.

---

## Historical notes for the previous release

The status, scripts and checksums described below refer to the earlier version only.

The golden ratio for line transversals to disjoint congruent disks

**MercuryOM · Computer-assisted research draft v1.0 · 27 December 2026**

Given a finite family of pairwise disjoint congruent closed disks in the plane, suppose every three admit a common line. How much must one enlarge each disk about its own center to guarantee a line meeting the entire family?

**This manuscript gives a computer-assisted proof that the sharp factor is**

$$
\varphi=\frac{1+\sqrt5}{2}.
$$

The regular pentagon attains the bound. The proof also covers some overlapping families. **The unrestricted Eckhoff–Dol’nikov conjecture for arbitrary overlaps remains outside this result.**

[Full proof in Chinese](Round2/proof.zh.md) · [Verification guide](#reproduction) · [References](#references)

## A stronger separation condition on the hull vertices

Normalize the common positive diameter to one. Let $X$ be the set of centers, and let $w(X)$ be the minimum width of a strip containing $X$. Assume that every triple has width at most one. If any two distinct **vertices of the convex hull** are at distance at least $3/5$, then $w(X)\le\varphi$. Interior points and points in the relative interiors of hull edges have no separation requirement. The triple hypothesis still applies to the entire input.

For a fixed normal, a line hits all enlarged disks exactly when their projected intervals share a point. This is equivalent to a projected center range at most the enlarged diameter. Minimizing over normals proves the width formulation. In the transversal-strip convention the sharp additional width for diameter-one disks is $\varphi-1=2\sin(\pi/10)$.

**Equality.** Under the hypotheses above, equality requires and is attained by a regular pentagonal hull of side $1/\sin(72^\circ)$. In the disjoint case there are exactly five disks at equality. Indeed, partition the pentagon into ten triangles by joining the center to the vertices and edge midpoints. Each triangle lies inside the open unit disk about its pentagon vertex, since the circumradius is $2/\sqrt5<1$ and half the side is less than one. Any extra center would be too close to a vertex.

## Structure of the proof

1. Retain only hull vertices. Use a diameter pair to normalize a possible extremal configuration and bound its diameter.
2. For at most five vertices, combine integer interval subdivision with a local rigidity certificate near the regular pentagon. The five-disk upper bound has prior literature.
3. With six or more vertices, maintain boxes that must contain all necessary support points. Exclude insufficient width or show that no sixth extreme point can coexist with the selected witnesses. Separation is essential here.

## Reproduction

Use Python 3.10+ with assertions enabled and GNU g++ supporting C++20 and signed 128-bit integers. From the repository root run the following in a POSIX shell. On Windows use the corresponding .exe filenames. Both Python checks use only the standard library. Do not pass the optional weight-generation argument.

~~~sh
python -B Round2/local_check.py
g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS -ftrapv Round2/check.cpp -o primary
./primary
python -B Audit2/audit.py
g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS -ftrapv Audit2/cover.cpp -o cover
./cover
~~~

| Check | Reference output | What to check |
| --- | --- | --- |
| [Local certificate](Round2/local_check.py) | [local.txt](Round2/local.txt) | 32 matrices, 448 signed coordinate bounds |
| [Main subdivision](Round2/check.cpp) | [run.txt](Round2/run.txt) | 57,825 five-vertex nodes, 4,046 separated-case roots, no unresolved roots |
| [Rational cross-check](Audit2/audit.py) | [audit.txt](Audit2/audit.txt) | Direct gradient bounds with the same supplied weights |
| [Separate covering implementation](Audit2/cover.cpp) | [cover.txt](Audit2/cover.txt) | 4,046 roots, final open count zero |

The Python cross-check verifies the supplied file hashes before recomputing bounds. The second C++ program uses a different subdivision for the separated case. These checks support the finite computations. They do not by themselves verify that the geometry reduces to the checked cases.

## References

- [Heppes (2005), p. 464](https://doi.org/10.1007/s00454-005-1181-3) records the conjectured transversal-strip bound for disjoint disks.
- [Jerónimo-Castro, A conjecture on line transversals to five unit discs](https://doi.org/10.1007/s40590-018-0193-y). We make no novelty claim for the five-disk upper bound.
- [Magazinov (2017)](https://arxiv.org/abs/1710.11073) discusses both constants and reports an upper bound of 1.645 for the unrestricted problem.

## Status

The argument received a separate internal AI-assisted review. It has not undergone external peer review. This release contains no Lean proof and claims no priority determination. AI systems contributed substantially to the mathematical arguments, implementation, checking and writing. All rights reserved for original contributions.
