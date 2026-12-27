# The width of regular nodal arcs on the flat two-dimensional torus

Let $\varphi$ be a nonzero real eigenfunction of frequency $\lambda>0$ on
$\mathbb R^2/\mathbb Z^2$. If a regular arc $C$ lies in its zero set, then
for each $\varepsilon>0$ its width satisfies

$$
w(C)<c_\varepsilon\lambda^{-1+\varepsilon}.
$$

The constant depends only on $\varepsilon$. The estimate holds for every
such arc, including an arc through a singular point of the zero set.
This is [Bourgain and Rudnick, Conjecture 1 (1.7)](https://arxiv.org/pdf/1012.3843v2#page=3),
problem P256 in [Paata Ivanisvili's collection](https://github.com/paatai/bourgain-problems).

The [accompanying preprint](https://doi.org/10.5281/zenodo.25675733)
gives the proof and a guide to the Lean declarations in Section 8.

## What Lean proves

[Challenge.lean](Challenge.lean) imports Mathlib and fixes both statements.
Its two placeholders let the Comparator check [Solution.lean](Solution.lean)
against an independent specification. The solution imports the proved
development and has no dependency on the challenge module.

| Declaration | Statement |
| --- | --- |
| `P256.conjecture1 : P256.Conjecture1` | The width bound above, with no arithmetic assumption. |
| `P256.cg_implies_conjecture1 : P256.CGBound → P256.Conjecture1` | The short arc bound for lattice points implies the width bound. |
| `ShortArc.conjecture_12_1` | The short arc bound used to discharge the hypothesis, proved in [AllRadii.lean](AllRadii.lean). |

The first two declarations are the Comparator targets. The third is a
dependency of the first. All three use only `propext`, `Classical.choice`
and `Quot.sound`.

### Conventions in the statement

* The eigenfunction is a finite Fourier sum over the integer vectors $\xi$ of
  length $\lambda$. Its phases are $e(\xi\cdot x)$ with $e(t)=\exp(2\pi i t)$.
  Opposite coefficients are complex conjugates. We take
  the real part and require a nonzero value somewhere. With unit periods
  the eigenvalue of $-\Delta$ is $4\pi^2\lambda^2$.
* In [Definition 1, (1.4)–(1.5)](https://arxiv.org/pdf/1012.3843v2#page=2),
  a lift of the arc has length $0<\ell<1$ and a unit-speed parametrization
  $\gamma$ with $\kappa<\lVert\gamma''\rVert<2\kappa$ and $2\kappa\ell<1$.
  These inequalities imply $\kappa>0$. Lean takes $\gamma$ to be $C^2$ on
  the real line. A $C^2$ curve on the closed interval has such an extension
  by continuing with the quadratic Taylor polynomials at its endpoints.
* Width is the infimum of widths of parallel strips containing the lifted
  arc. Two lifts differ by an integer translation, which preserves width.
  [Sanity.lean](P256/Sanity.lean) proves the frequency characterization
  and bounds on the infimum. Periodicity follows term by term since both frequency coordinates are integers. The formal statement starts from
  Fourier sums and lifted arcs. It does not formalize the spectral theorem
  or the covering-space reduction.
* The source requests a positive $c_\varepsilon$. Lean quantifies over real
  $c$. Replacing it by $\max(c,1)$ preserves the inequality since
  $\lambda^{-1+\varepsilon}>0$.

## How the proof works

1. [Claim I](P256/ClaimI/Final.lean) starts with an arc that is too wide.
   In a suitable tangent frame a part of it is a graph with a holomorphic
   extension. A [Gaussian estimate](P256/Bernstein/Direct.lean) and a
   [spectral cut](P256/ClaimI/SpectralCut.lean) isolate a nonempty family of
   frequencies in a short circular arc. The associated sum of plane waves,
   normalized by the sum of the coefficient magnitudes, is exponentially
   small along the extended graph.
2. [Assembly](P256/Assembly.lean) uses the Cilleruelo–Granville estimate to
   bound the number of frequencies independently of $\lambda$.
   [Claim II](P256/ClaimII/Final.lean) gives a lower bound by a negative
   power of $\lambda$ somewhere on the extended graph for any such bounded family.
   The [uniform specialization step](P256/ClaimII/Transfer.lean) uses
   Chevalley's theorem to transfer an algebraic obstruction to this estimate.
   Curvature supplies the nondegeneracy needed for the estimate. At large
   frequencies the bounds contradict each other. A geometric width estimate
   covers the bounded range.
3. [Cilleruelo and Granville, Conjecture 12.1](https://dms.umontreal.ca/~andrew/PDF/closelattice.pdf#page=25)
   bounds the number of lattice points on any arc of length at most
   $R^{1-\varepsilon}$ on the origin-centered circle of radius $R>0$.
   [P232.lean](P232.lean) and [AllRadii.lean](AllRadii.lean) supply the
   proof. Normalized squared chords yield rational numbers with a common
   denominator. A [local estimate](ChordLocal.lean) and an
   [algebraic obstruction](ChordObstruction.lean) restrict their possible
   tuples. A [grid argument](ChordGeometry.lean) bounds the number of
   distinct chords, hence of points.

## Reproduce the checks

This tree contains the compact proof. [PRUNING.md](PRUNING.md) gives the measured dependency counts, original source ranges, and commands for reproducing the reduction from the full source snapshot.


Use Lean and Mathlib v4.35.0. The [manifest](lake-manifest.json) pins
Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run these commands
from the repository root. The cache step is optional. The Comparator
requires a Linux host with bubblewrap and user namespaces available.

```bash
(cd vendor && sha256sum --quiet --check OAI/SHA256SUMS)
echo 'b9b46781fe9588eb5f12cff2f1c1c910aec7d32e861a7d89b86673343ae6dabf  vendor/Access.lean' | sha256sum --check
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import Solution
#print axioms P256.conjecture1
#print axioms P256.cg_implies_conjecture1
#print axioms ShortArc.conjecture_12_1
LEAN
lake env leanchecker --fresh Solution
lake comparator --config comparator-p256.json
```

## Prior work, authorship and licenses

[Artyom Radomskii, Corollary 1.2](https://arxiv.org/abs/2612.26799)
gave the first published proof of the short arc bound that we know of. His preprint and
our independent Lean proof date from 16 December 2026. The
[P232 formalization](https://github.com/paatai/bourgain-problems/pull/6)
is included here in reduced form. It uses OpenAI's
[integer Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean)
and [truncated chart inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Boundary/TruncatedCosts.lean)
through [CRX's interface](https://github.com/max-otc/crx-erdos-782/blob/5963ea671c48632623a740ffb9e18551007b6729/Access.lean).
The specialization argument draws on CRX's `GridDescent` and `GridVojta`.

Vaios Laschos directed the project. AI agents working with Codex, Gemini,
Hermes and Claude found the proof, wrote the Lean code and checked the
arguments. [formalization.yaml](formalization.yaml)
records their roles and the correspondence with the source statements.

This project uses the [Apache License 2.0](LICENSE).
[NOTICE](NOTICE) lists the third-party sources and changes. The vendored
licenses, compatibility notes and checksums remain with the source files.
