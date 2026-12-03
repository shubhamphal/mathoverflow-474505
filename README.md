# Additive Characters and Reduced GNS Cohomology of Coarse Quotient Maps on Amenable Groups (MathOverflow 474505)

This repository contains a self-contained Lean 4 negative resolution of both parts of [MathOverflow question 474505](https://mathoverflow.net/questions/474505) (posed by Narutaka Ozawa on July 5, 2024), together with a complete extremal-mean phase classification, a separation theorem, three positive converses, and a 20-page AMS paper in [`paper/mathoverflow_474505.pdf`](paper/mathoverflow_474505.pdf) ([LaTeX source](paper/mathoverflow_474505.tex)).

## Mathematical summary

Let $G$ be a finitely generated amenable group, let $q : G \to \mathbb{R}$ be a coarse quotient map whose displacement $1$-cocycle $\sigma : G \to \ell^\infty(G)$, $\sigma(s)(x) = q(x) - q(s^{-1} x)$, is bounded, and let $\nu$ be an extremal left-invariant mean on $\ell^\infty(G)$ with GNS orthogonal representation on $L^2(\nu)$. Ozawa (MathOverflow 474505) asked whether (1) $\sigma$ always defines a nonzero class in reduced first cohomology $\overline{H}^1(G, L^2(\nu))$ and (2) the additive character $\nu \circ \sigma : G \to \mathbb{R}$ is always nonzero.

We resolve both (1) and (2) negatively and formalize eleven theorems in namespace `Mathoverflow474505`:

1. **GNS invariance and character lower bound** (`gnsRepresentation_nonempty_and_unique`, `character_nonzero_implies_reduced_nonzero`): Existence and $G$-equivariant isometric uniqueness of $L^2(\nu)$, additivity of $\nu \circ \sigma$, and the implication $\nu \circ \sigma \neq 0 \implies [\sigma] \neq 0$ in $\overline{H}^1(G, L^2(\nu))$.
2. **Counterexamples on lamplighter and torsion-free wreath products** (`mathoverflow_474505`, `mathoverflow_474505_simultaneous_left_right`, `mathoverflow_474505_torsionFree`, `not_mathoverflow_474505`): On $(\mathbb{Z}/3\mathbb{Z}) \wr \mathbb{Z}$, a drift-toward-zero Bass-Serre folding quotient $q : G \to \mathbb{Z} \subset \mathbb{R}$ has $\ell^\infty$-nontrivial $1$-Lipschitz cocycle collapsing to an exact $1$-coboundary $\sigma(s) = \xi - s \cdot \xi$ in $L^2(\nu)$ (with zero-mean primitive of norm $\|\xi\| = 2$, $\|\sigma(t)\|^2 = 8/9$, and $\nu \circ \sigma = 0$, despite $\mathrm{Hom}(G, \mathbb{R}) \neq 0$) for an extremal left-invariant mean $\nu$. Coupling two independent lamp layers yields simultaneous left- and right-word-metric counterexamples on $(\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}) \wr \mathbb{Z}$ and on torsion-free $(\mathbb{Z} \times \mathbb{Z}) \wr \mathbb{Z}$, refuting the universal statement for both `leftWordDist` and `rightWordDist`.
3. **Three-phase classification and universal separation** (`lamplighter_invariantMean_law_and_trichotomy`, `dihedralProd_universal_separation`): Exact stationary law $\nu(\mathbf{1}_{q = m}) = 2^{-|m|} p_0$, identity $(\nu \circ \sigma)(t) = (r_+ - r_-)/3$, and nonempty three-phase trichotomy of all extremal left-invariant means on $((\mathbb{Z}/3\mathbb{Z}) \wr \mathbb{Z}, q)$; and on $D_\infty \times D_\infty$ with $q((m, \varepsilon_1), (n, \varepsilon_2)) = |m| - |n|$, universal vanishing $\nu \circ \sigma = 0$ paired with $[\sigma] \neq 0$ in $\overline{H}^1(G, L^2(\nu))$ for every left-invariant mean $\nu$.
4. **Positive converses** (`quadraticGrowth_unreduced_cohomology_nonzero`, `abelian_exists_extremal_character_nonzero`, `int_forall_mean_character_nonzero`): Nonvanishing of unreduced cohomology $H^1(G, L^2(\nu))$ for all finitely generated groups of at most quadratic word-ball growth and all left-invariant means; existence of an extremal invariant mean with $\nu \circ \sigma \neq 0$ on every finitely generated commutative group; and universal nonvanishing $(\nu \circ \sigma)(1) \neq 0$ across all invariant means on $\mathbb{Z}$.

## Repository layout

- `Mathoverflow474505.lean` (8,620 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow474505`) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (623 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution specification verifying all eleven exported theorems with [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_474505.tex`, `paper/mathoverflow_474505.pdf`: 20-page AMS paper aligned with the public declarations in `Mathoverflow474505.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib build configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
