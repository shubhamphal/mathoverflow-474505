module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual


@[expose] public section

namespace Mathoverflow474505

universe u

/-- A finite subset `S` of a group `G` is a symmetric generating set if it is closed under
inversion and generates `G`. -/
def IsSymmGenSet {G : Type u} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

/-- Word length of `g ∈ G` with respect to a finite subset `S ⊆ G`. -/
noncomputable def wordLength {G : Type u} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g}

/-- The left-invariant word metric `d_L(x, y) = |x⁻¹ y|_S` on `G`. -/
noncomputable def leftWordDist {G : Type u} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (wordLength S (x⁻¹ * y) : ℝ)

/-- The right-invariant word metric `d_R(x, y) = |y x⁻¹|_S` on `G`. -/
noncomputable def rightWordDist {G : Type u} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (wordLength S (y * x⁻¹) : ℝ)

/-- A map `q : X → ℝ` from a space equipped with distance `d` is a coarse quotient map if there
exists `K > 0` such that for every `R > 0` there exists `T > 0` satisfying both the uniform
bornological bound `q(B(x, R)) ⊆ B(q(x), T)` and the uniform large-scale openness condition
`B(q(x), R) ⊆ N_K(q(B(x, T)))` at every basepoint `x ∈ X`. -/
def IsCoarseQuotient {X : Type u} (d : X → X → ℝ) (q : X → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧ ∀ x : X,
    (∀ y : X, d x y ≤ R → |q y - q x| ≤ T) ∧
    (∀ r : ℝ, |r - q x| ≤ R → ∃ y : X, d x y ≤ T ∧ |r - q y| ≤ K)

/-- The real Banach space `ℓ^∞(G)` of bounded real-valued functions on `G`. -/
abbrev BoundedFunc (G : Type u) : Type u :=
  lp (fun _ : G => ℝ) ⊤

/-- The constant function `1` in `ℓ^∞(G)`. -/
noncomputable def constOne (G : Type u) : BoundedFunc G :=
  ⟨fun _ => 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ => le_of_eq norm_one⟩⟩

/-- Pointwise multiplication on `ℓ^∞(G)`. -/
noncomputable def pointwiseMul {G : Type u} (f g : BoundedFunc G) : BoundedFunc G :=
  ⟨fun x => f x * g x, memℓp_infty ⟨‖f‖ * ‖g‖, Set.forall_mem_range.2 fun x =>
    (norm_mul (f x) (g x)).trans_le (mul_le_mul
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero g x)
      (norm_nonneg (g x)) (norm_nonneg f))⟩⟩

/-- Left regular translation `(s · f)(x) = f(s⁻¹ x)` on `ℓ^∞(G)`. -/
noncomputable def leftShift {G : Type u} [Group G] (s : G) (f : BoundedFunc G) : BoundedFunc G :=
  ⟨fun x => f (s⁻¹ * x), memℓp_infty ⟨‖f‖, Set.forall_mem_range.2 fun x =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (s⁻¹ * x)⟩⟩

/-- A linear functional `ν : ℓ^∞(G) → ℝ` is a left-invariant mean if it is positive, unital,
and invariant under `leftShift`. -/
def IsInvariantMean {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ ν f) ∧
  ν (constOne G) = 1 ∧
  ∀ (s : G) (f : BoundedFunc G), ν (leftShift s f) = ν f

/-- A discrete group `G` is amenable if `ℓ^∞(G)` admits a left-invariant mean. -/
def IsAmenable (G : Type u) [Group G] : Prop :=
  ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean ν

/-- An extremal left-invariant mean is an extreme point of the convex set of all left-invariant
means on `ℓ^∞(G)`. -/
def IsExtremalMean {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  ν ∈ Set.extremePoints ℝ {μ : BoundedFunc G →ₗ[ℝ] ℝ | IsInvariantMean μ}

/-- Boundedness of all left-displacement differences `x ↦ q(x) - q(s⁻¹ x)`. -/
def IsCocycleBounded {G : Type u} [Group G] (q : G → ℝ) : Prop :=
  ∀ s : G, BddAbove (Set.range fun x : G => ‖q x - q (s⁻¹ * x)‖)

/-- The `1`-cocycle `σ : G → ℓ^∞(G)` associated to `q : G → ℝ`, given by
`σ(s)(x) = q(x) - q(s⁻¹ x)`. -/
noncomputable def coarseCocycle {G : Type u} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q)
    (s : G) : BoundedFunc G :=
  ⟨fun x => q x - q (s⁻¹ * x), memℓp_infty (hq s)⟩

/-- The additive character `ν ∘ σ : G → ℝ` obtained by pairing a left-invariant mean `ν` with
`coarseCocycle q hq`. -/
noncomputable def meanCharacter {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) (q : G → ℝ)
    (hq : IsCocycleBounded q) (s : G) : ℝ :=
  ν (coarseCocycle q hq s)

/-- A Gelfand-Naimark-Segal (GNS) Hilbert space realization `L^2(ν)` of a left-invariant mean `ν`,
consisting of a complete real inner product space `H`, a linear map `embed : ℓ^∞(G) → H` with
dense range and inner product `⟪embed f, embed g⟫ = ν(f g)`, and an orthogonal `G`-action
`act : G → H →ₗᵢ[ℝ] H` extending `leftShift`. -/
structure GNSRepresentation {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Type (u + 1) where
  /-- Underlying real Hilbert space `L^2(ν)`. -/
  H : Type u
  /-- Normed additive group structure on `H`. -/
  instNormed : NormedAddCommGroup H
  /-- Real inner product space structure on `H`. -/
  instInner : InnerProductSpace ℝ H
  /-- Completeness of `H`. -/
  instComplete : CompleteSpace H
  /-- Canonical linear map `ℓ^∞(G) → L^2(ν)`. -/
  embed : BoundedFunc G →ₗ[ℝ] H
  /-- Density of the image of `ℓ^∞(G)` in `L^2(ν)`. -/
  dense_embed : DenseRange embed
  /-- GNS inner product identity `⟪embed f, embed g⟫ = ν(f g)`. -/
  inner_embed : ∀ f g : BoundedFunc G,
    @inner ℝ H instInner.toInner (embed f) (embed g) = ν (pointwiseMul f g)
  /-- Orthogonal representation of `G` on `L^2(ν)` extending `leftShift`. -/
  act : G → H →ₗᵢ[ℝ] H
  /-- Identity element acts trivially. -/
  act_one : ∀ ξ : H, act 1 ξ = ξ
  /-- Multiplicativity of the action. -/
  act_mul : ∀ (s t : G) (ξ : H), act (s * t) ξ = act s (act t ξ)
  /-- Equivariance of `embed` with respect to `leftShift`. -/
  act_embed : ∀ (s : G) (f : BoundedFunc G), act s (embed f) = embed (leftShift s f)

/-- A `1`-cocycle `σ : G → ℓ^∞(G)` vanishes in unreduced cohomology `H^1(G, L^2(ν))` if its image
in `L^2(ν)` is an exact `1`-coboundary `s ↦ ξ - s · ξ`. -/
def IsCoboundaryInGNS {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (σ : G → BoundedFunc G) : Prop :=
  let _ : NormedAddCommGroup R.H := R.instNormed
  ∃ ξ : R.H, ∀ s : G, R.embed (σ s) = ξ - R.act s ξ

/-- A `1`-cocycle `σ : G → ℓ^∞(G)` vanishes in reduced cohomology `H̄^1(G, L^2(ν))` if its image in
`L^2(ν)` belongs to the closure of the `1`-coboundaries for the topology of pointwise convergence
on `G`. -/
def IsReducedCoboundaryInGNS {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (σ : G → BoundedFunc G) : Prop :=
  let _ : NormedAddCommGroup R.H := R.instNormed
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ ξ : R.H, ∀ s ∈ F, ‖R.embed (σ s) - (ξ - R.act s ξ)‖ < ε

/-- The drift-toward-zero Bass-Serre automaton step `ℤ → ZMod 3 → ℤ`: residue `1` increments by
`1`, residue `2` decrements by `1`, and residue `0` moves one unit toward `0` (fixing `0`). -/
def driftStep (z : ℤ) (b : ZMod 3) : ℤ :=
  if b = 1 then z + 1
  else if b = 2 then z - 1
  else if 0 < z then z - 1
  else if z < 0 then z + 1
  else 0

/-- The underlying type of the `2`-generated lamplighter group `(ℤ/3ℤ) ≀ ℤ`. -/
structure Lamplighter : Type where
  /-- Finitely supported lamp configuration `ℤ →₀ ZMod 3`. -/
  lamp : ℤ →₀ ZMod 3
  /-- Cursor position in `ℤ`. -/
  pos : ℤ

/-- Left translation of a finitely supported configuration by `k ∈ ℤ`: `(shiftFinsupp k f)(j) =
f(j - k)`. -/
noncomputable def shiftFinsupp {A : Type*} [Zero A] (k : ℤ) (f : ℤ →₀ A) : ℤ →₀ A :=
  f.equivMapDomain (Equiv.addRight k)

/-- Multiplication `(g, l) * (f, k) = (g + shift l f, l + k)` on `Lamplighter`. -/
noncomputable def Lamplighter.mul (x y : Lamplighter) : Lamplighter :=
  ⟨x.lamp + shiftFinsupp x.pos y.lamp, x.pos + y.pos⟩

/-- Identity element `(0, 0)` of `Lamplighter`. -/
def Lamplighter.one : Lamplighter :=
  ⟨0, 0⟩

/-- Inverse `(f, k)⁻¹ = (-shift (-k) f, -k)` on `Lamplighter`. -/
noncomputable def Lamplighter.inv (x : Lamplighter) : Lamplighter :=
  ⟨-(shiftFinsupp (-x.pos) x.lamp), -x.pos⟩

/-- Lamp generator `a = (δ₀, 0)` of order `3` in `Lamplighter`. -/
noncomputable def lampFlip : Lamplighter :=
  ⟨Finsupp.single 0 1, 0⟩

/-- Shift generator `t = (0, 1)` of infinite order in `Lamplighter`. -/
def lampShift : Lamplighter :=
  ⟨0, 1⟩

/-- Iterated fold of `driftStep` along `f` over the `n` consecutive indices
`start, start + 1, ..., start + n - 1`. -/
def foldDrift (f : ℤ → ZMod 3) (start : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => driftStep (foldDrift f start n) (f (start + (n : ℤ)))

/-- Minimal nonnegative depth `L` such that every index in `s : Finset ℤ` satisfies `m - L ≤ j`. -/
def supportDepth (s : Finset ℤ) (m : ℤ) : ℕ :=
  s.sup fun j => (m - j).toNat

/-- Folding value `z_m(f) ∈ ℤ` obtained by running `driftStep` from `0` across all indices
`j < m` starting below the support of `f`. -/
def driftFoldAt (f : ℤ →₀ ZMod 3) (m : ℤ) : ℤ :=
  let L := supportDepth f.support m
  foldDrift (fun j => f j) (m - (L : ℤ)) L

/-- Integer-valued coarse quotient map `q_ℤ(f, k) = z₀(f)` on `Lamplighter`. -/
def lampQuotientInt (x : Lamplighter) : ℤ :=
  driftFoldAt x.lamp 0

/-- Real-valued coarse quotient map `q(f, k) = (z₀(f) : ℝ)` on `Lamplighter`. -/
def lampQuotient (x : Lamplighter) : ℝ :=
  (lampQuotientInt x : ℝ)

/-- Bounded indicator function `1_{q = m} ∈ ℓ^∞(Lamplighter)` of the fiber `{x | q_ℤ(x) = m}`. -/
noncomputable def lampLevelInd (m : ℤ) : BoundedFunc Lamplighter :=
  ⟨fun x => if lampQuotientInt x = m then 1 else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun x =>
      if h : lampQuotientInt x = m then
        (congrArg norm (if_pos h)).trans_le (le_of_eq norm_one)
      else
        (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one)⟩⟩

/-- Bounded upper-tail indicator `1_{q > M} ∈ ℓ^∞(Lamplighter)` for `M : ℕ`. -/
noncomputable def lampUpperTail (M : ℕ) : BoundedFunc Lamplighter :=
  ⟨fun x => if (M : ℤ) < lampQuotientInt x then 1 else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun x =>
      if h : (M : ℤ) < lampQuotientInt x then
        (congrArg norm (if_pos h)).trans_le (le_of_eq norm_one)
      else
        (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one)⟩⟩

/-- Bounded lower-tail indicator `1_{q < -M} ∈ ℓ^∞(Lamplighter)` for `M : ℕ`. -/
noncomputable def lampLowerTail (M : ℕ) : BoundedFunc Lamplighter :=
  ⟨fun x => if lampQuotientInt x < -(M : ℤ) then 1 else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun x =>
      if h : lampQuotientInt x < -(M : ℤ) then
        (congrArg norm (if_pos h)).trans_le (le_of_eq norm_one)
      else
        (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one)⟩⟩

/-- Escape mass `r₊(ν) = inf_{M ∈ ℕ} ν(1_{q > M})` of a mean `ν` toward `+∞`. -/
noncomputable def upperEscape (ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ) : ℝ :=
  ⨅ M : ℕ, ν (lampUpperTail M)

/-- Escape mass `r₋(ν) = inf_{M ∈ ℕ} ν(1_{q < -M})` of a mean `ν` toward `-∞`. -/
noncomputable def lowerEscape (ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ) : ℝ :=
  ⨅ M : ℕ, ν (lampLowerTail M)

/-- The restricted wreath product `(A × A) ≀ ℤ = (⊕_ℤ A) × (⊕_ℤ A) ⋊ ℤ` for an abelian lamp group
`A`, supporting simultaneous left-invariant and right-invariant word-metric counterexamples for both
`A = ZMod 3` and `A = ℤ`. -/
structure DoubleWreath (A : Type) [Zero A] : Type where
  /-- First finitely supported lamp configuration `ℤ →₀ A`. -/
  lamp1 : ℤ →₀ A
  /-- Second finitely supported lamp configuration `ℤ →₀ A`. -/
  lamp2 : ℤ →₀ A
  /-- Cursor position in `ℤ`. -/
  pos : ℤ

/-- Semidirect-product multiplication on `DoubleWreath A`. -/
noncomputable def DoubleWreath.mul {A : Type} [AddZeroClass A]
    (x y : DoubleWreath A) : DoubleWreath A :=
  ⟨x.lamp1 + shiftFinsupp x.pos y.lamp1, x.lamp2 + shiftFinsupp x.pos y.lamp2, x.pos + y.pos⟩

/-- Identity element of `DoubleWreath A`. -/
def DoubleWreath.one (A : Type) [Zero A] : DoubleWreath A :=
  ⟨0, 0, 0⟩

/-- Semidirect-product inverse on `DoubleWreath A`. -/
noncomputable def DoubleWreath.inv {A : Type} [AddGroup A] (x : DoubleWreath A) : DoubleWreath A :=
  ⟨-(shiftFinsupp (-x.pos) x.lamp1), -(shiftFinsupp (-x.pos) x.lamp2), -x.pos⟩

/-- First lamp generator `(δ₀(a), 0, 0)` of `DoubleWreath A`. -/
noncomputable def dwFlip1 {A : Type} [Zero A] (a : A) : DoubleWreath A :=
  ⟨Finsupp.single 0 a, 0, 0⟩

/-- Second lamp generator `(0, δ₀(a), 0)` of `DoubleWreath A`. -/
noncomputable def dwFlip2 {A : Type} [Zero A] (a : A) : DoubleWreath A :=
  ⟨0, Finsupp.single 0 a, 0⟩

/-- Shift generator `(0, 0, 1)` of `DoubleWreath A`. -/
def dwShift (A : Type) [Zero A] : DoubleWreath A :=
  ⟨0, 0, 1⟩

/-- Coordinatewise reduction of `f : ℤ →₀ A` along an additive homomorphism `π : A →+ ZMod 3`. -/
noncomputable def mapMod3 {A : Type} [AddZeroClass A] (π : A →+ ZMod 3)
    (f : ℤ →₀ A) : ℤ →₀ ZMod 3 :=
  f.mapRange π π.map_zero

/-- Combined left/right Bass-Serre folding map `Q(f₁, f₂, k) = z₀(π ∘ f₁) + z_k(π ∘ f₂)` on
`DoubleWreath A`. -/
noncomputable def dwQuotient {A : Type} [AddZeroClass A] (π : A →+ ZMod 3)
    (x : DoubleWreath A) : ℝ :=
  ((driftFoldAt (mapMod3 π x.lamp1) 0 + driftFoldAt (mapMod3 π x.lamp2) x.pos : ℤ) : ℝ)

/-- The `3`-generated metabelian amenable wreath product `(ℤ/3ℤ × ℤ/3ℤ) ≀ ℤ`. -/
abbrev DoubleLamplighter : Type :=
  DoubleWreath (ZMod 3)

/-- Simultaneous left/right word-metric coarse quotient map on `DoubleLamplighter`. -/
noncomputable def doubleLampQuotient (x : DoubleLamplighter) : ℝ :=
  dwQuotient (AddMonoidHom.id (ZMod 3)) x

/-- The `3`-generated torsion-free metabelian amenable wreath product `(ℤ × ℤ) ≀ ℤ`. -/
abbrev TorsionFreeDoubleWreath : Type :=
  DoubleWreath ℤ

/-- Simultaneous left/right word-metric coarse quotient map on `TorsionFreeDoubleWreath`. -/
noncomputable def torsionFreeQuotient (x : TorsionFreeDoubleWreath) : ℝ :=
  dwQuotient (Int.castAddHom (ZMod 3)) x

/-- The infinite dihedral group `D_∞ = ℤ ⋊ (ℤ/2ℤ)`, generated by two involutions. -/
structure InfDihedral : Type where
  /-- Translation coordinate in `ℤ`. -/
  trans : ℤ
  /-- Reflection parity in `Bool`. -/
  refl : Bool

/-- Multiplication `(m, b) * (n, c) = (m + (-1)^b n, b ⊕ c)` on `InfDihedral`. -/
def InfDihedral.mul (x y : InfDihedral) : InfDihedral :=
  ⟨x.trans + (if x.refl then -y.trans else y.trans), xor x.refl y.refl⟩

/-- Identity element `(0, false)` of `InfDihedral`. -/
def InfDihedral.one : InfDihedral :=
  ⟨0, false⟩

/-- Inverse on `InfDihedral`. -/
def InfDihedral.inv (x : InfDihedral) : InfDihedral :=
  ⟨if x.refl then x.trans else -x.trans, x.refl⟩

/-- Reflection generator `r₀ = (0, true)` of order `2` in `InfDihedral`. -/
def dihedralRefl0 : InfDihedral :=
  ⟨0, true⟩

/-- Reflection generator `r₁ = (1, true)` of order `2` in `InfDihedral`. -/
def dihedralRefl1 : InfDihedral :=
  ⟨1, true⟩

/-- The virtually abelian direct product `D_∞ × D_∞`. -/
abbrev DihedralProd : Type :=
  InfDihedral × InfDihedral

/-- Simultaneous left/right word-metric coarse quotient map `q((m, ε₁), (n, ε₂)) = |m| - |n|` on
`DihedralProd`. -/
def dihedralQuotient (x : DihedralProd) : ℝ :=
  ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ)

/-- A group `G` has at most quadratic word-ball growth with respect to `S` if there exists `C > 0`
such that every finite subset of the `r`-ball `{g ∈ G | |g|_S ≤ r}` has cardinality at most
`C (r + 1)^2`. -/
def HasQuadraticGrowth {G : Type u} [Group G] (S : Finset G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (B : Finset G),
    (∀ g ∈ B, wordLength S g ≤ r) → (B.card : ℝ) ≤ C * ((r : ℝ) + 1) ^ 2

/-- Canonical group structure on `Lamplighter = (ℤ/3ℤ) ≀ ℤ`. -/
noncomputable instance instGroupLamplighter : Group Lamplighter where
  mul := Lamplighter.mul
  one := Lamplighter.one
  inv := Lamplighter.inv
  mul_assoc x y z := by
    cases x with | mk fx px =>
    cases y with | mk fy py =>
    cases z with | mk fz pz =>
    refine congrArg₂ Lamplighter.mk (Finsupp.ext fun j => ?_) (add_assoc px py pz)
    change (fx j + fy (j + -px)) + fz (j + -(px + py)) =
      fx j + (fy (j + -px) + fz ((j + -px) + -py))
    have hidx : j + -(px + py) = j + -px + -py := by ring
    rw [hidx, add_assoc]
  one_mul x := by
    cases x with | mk fx px =>
    refine congrArg₂ Lamplighter.mk (Finsupp.ext fun j => ?_) (zero_add px)
    change (0 : ZMod 3) + fx (j + -(0 : ℤ)) = fx j
    simp
  mul_one x := by
    cases x with | mk fx px =>
    refine congrArg₂ Lamplighter.mk (Finsupp.ext fun j => ?_) (add_zero px)
    change fx j + (0 : ZMod 3) = fx j
    exact add_zero _
  inv_mul_cancel x := by
    cases x with | mk fx px =>
    exact congrArg₂ Lamplighter.mk (neg_add_cancel _) (neg_add_cancel px)

/-- Canonical group structure on `DoubleWreath A = (A × A) ≀ ℤ`. -/
noncomputable instance instGroupDoubleWreath (A : Type) [AddCommGroup A] :
    Group (DoubleWreath A) where
  mul := DoubleWreath.mul
  one := DoubleWreath.one A
  inv := DoubleWreath.inv
  mul_assoc x y z := by
    cases x with | mk f1 f2 px =>
    cases y with | mk g1 g2 py =>
    cases z with | mk h1 h2 pz =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    have hidx : ∀ j : ℤ, j + -(px + py) = j + -px + -py := fun j => by ring
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_, add_assoc px py pz⟩
    · change (f1 j + g1 (j + -px)) + h1 (j + -(px + py)) =
        f1 j + (g1 (j + -px) + h1 (j + -px + -py))
      rw [hidx j, add_assoc]
    · change (f2 j + g2 (j + -px)) + h2 (j + -(px + py)) =
        f2 j + (g2 (j + -px) + h2 (j + -px + -py))
      rw [hidx j, add_assoc]
  one_mul x := by
    cases x with | mk f1 f2 px =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_, zero_add px⟩
    · change (0 : A) + f1 (j + -(0 : ℤ)) = f1 j; simp
    · change (0 : A) + f2 (j + -(0 : ℤ)) = f2 j; simp
  mul_one x := by
    cases x with | mk f1 f2 px =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_, add_zero px⟩
    · change f1 j + (0 : A) = f1 j; exact add_zero _
    · change f2 j + (0 : A) = f2 j; exact add_zero _
  inv_mul_cancel x := by
    cases x with | mk f1 f2 px =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    exact ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel px⟩

/-- Canonical group structure on the infinite dihedral group `InfDihedral = D_∞`. -/
instance instGroupInfDihedral : Group InfDihedral where
  mul := InfDihedral.mul
  one := InfDihedral.one
  inv := InfDihedral.inv
  mul_assoc x y z := by
    cases x with | mk mx bx =>
    cases y with | mk my by_ =>
    cases z with | mk mz bz =>
    refine congrArg₂ InfDihedral.mk ?_ (Bool.xor_assoc bx by_ bz)
    cases bx <;> cases by_ <;>
      [change mx + my + mz = mx + (my + mz);
      change mx + my + -mz = mx + (my + -mz);
      change mx + -my + -mz = mx + -(my + mz);
      change mx + -my + mz = mx + -(my + -mz)] <;> ring
  one_mul x := by
    cases x with | mk mx bx =>
    change InfDihedral.mk (0 + mx) (xor false bx) = InfDihedral.mk mx bx
    simp
  mul_one x := by
    cases x with | mk mx bx =>
    change InfDihedral.mk (mx + if bx then -0 else 0) (xor bx false) = InfDihedral.mk mx bx
    cases bx <;> simp
  inv_mul_cancel x := by
    cases x with | mk mx bx =>
    refine congrArg₂ InfDihedral.mk ?_ (Bool.xor_self bx)
    cases bx <;>
      [exact neg_add_cancel mx; exact add_neg_cancel mx]

theorem gnsRepresentation_nonempty_and_unique {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) :
    Nonempty (GNSRepresentation ν) ∧
    (∀ R₁ R₂ : GNSRepresentation ν,
      let _ : NormedAddCommGroup R₁.H := R₁.instNormed
      let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
      let _ : NormedAddCommGroup R₂.H := R₂.instNormed
      let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
      (∃ U : R₁.H ≃ₗᵢ[ℝ] R₂.H,
        (∀ f : BoundedFunc G, U (R₁.embed f) = R₂.embed f) ∧
        (∀ (s : G) (ξ : R₁.H), U (R₁.act s ξ) = R₂.act s (U ξ))) ∧
      (∀ σ : G → BoundedFunc G,
        (IsCoboundaryInGNS R₁ σ ↔ IsCoboundaryInGNS R₂ σ) ∧
        (IsReducedCoboundaryInGNS R₁ σ ↔ IsReducedCoboundaryInGNS R₂ σ))) := by
  sorry

theorem character_nonzero_implies_reduced_nonzero {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) (R : GNSRepresentation ν)
    (q : G → ℝ) (hq : IsCocycleBounded q) :
    (∀ s t : G, meanCharacter ν q hq (s * t) = meanCharacter ν q hq s + meanCharacter ν q hq t) ∧
    (∀ (s : G) (ξ : R.H),
      let _ : NormedAddCommGroup R.H := R.instNormed
      |meanCharacter ν q hq s| ≤ ‖R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ)‖) ∧
    ((∃ s : G, meanCharacter ν q hq s ≠ 0) →
      ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq)) := by
  sorry

theorem mathoverflow_474505 :
    ∃ (S : Finset Lamplighter),
      IsSymmGenSet S ∧
      IsAmenable Lamplighter ∧
      IsCoarseQuotient (rightWordDist S) lampQuotient ∧
      Function.Surjective lampQuotientInt ∧
      (∀ hq : IsCocycleBounded lampQuotient,
        ¬ ∃ u : BoundedFunc Lamplighter,
          ∀ s : Lamplighter, coarseCocycle lampQuotient hq s = u - leftShift s u) ∧
      (∃ χ : Lamplighter →* Multiplicative ℝ, ∃ g : Lamplighter,
        Multiplicative.toAdd (χ g) ≠ 0) ∧
      ∃ (hq : IsCocycleBounded lampQuotient) (ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ),
        IsExtremalMean ν ∧
        (∀ s : Lamplighter, meanCharacter ν lampQuotient hq s = 0) ∧
        ∀ R : GNSRepresentation ν,
          let _ : NormedAddCommGroup R.H := R.instNormed
          (∃ ξ : R.H,
            (∀ s : Lamplighter, R.embed (coarseCocycle lampQuotient hq s) = ξ - R.act s ξ) ∧
            @inner ℝ R.H R.instInner.toInner ξ (R.embed (constOne Lamplighter)) = 0 ∧
            ‖ξ‖ = 2) ∧
          IsCoboundaryInGNS R (coarseCocycle lampQuotient hq) ∧
          IsReducedCoboundaryInGNS R (coarseCocycle lampQuotient hq) ∧
          ‖R.embed (coarseCocycle lampQuotient hq lampShift)‖ ^ 2 = 8 / 9 := by
  sorry

theorem mathoverflow_474505_simultaneous_left_right :
    ∃ (S : Finset DoubleLamplighter),
      IsSymmGenSet S ∧
      IsAmenable DoubleLamplighter ∧
      IsCoarseQuotient (leftWordDist S) doubleLampQuotient ∧
      IsCoarseQuotient (rightWordDist S) doubleLampQuotient ∧
      (∀ z : ℤ, ∃ x : DoubleLamplighter, doubleLampQuotient x = (z : ℝ)) ∧
      ∃ (hq : IsCocycleBounded doubleLampQuotient),
        (¬ ∃ u : BoundedFunc DoubleLamplighter,
          ∀ s : DoubleLamplighter,
            coarseCocycle doubleLampQuotient hq s = u - leftShift s u) ∧
        (∃ χ : DoubleLamplighter →* Multiplicative ℝ, ∃ g : DoubleLamplighter,
          Multiplicative.toAdd (χ g) ≠ 0) ∧
        ∃ ν : BoundedFunc DoubleLamplighter →ₗ[ℝ] ℝ,
          IsExtremalMean ν ∧
          (∀ s : DoubleLamplighter, meanCharacter ν doubleLampQuotient hq s = 0) ∧
          ∀ R : GNSRepresentation ν,
            let _ : NormedAddCommGroup R.H := R.instNormed
            IsCoboundaryInGNS R (coarseCocycle doubleLampQuotient hq) ∧
            IsReducedCoboundaryInGNS R (coarseCocycle doubleLampQuotient hq) ∧
            ‖R.embed (coarseCocycle doubleLampQuotient hq (dwShift (ZMod 3)))‖ ^ 2 = 8 / 9 := by
  sorry

theorem mathoverflow_474505_torsionFree :
    (∀ (g : TorsionFreeDoubleWreath) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
    ∃ (S : Finset TorsionFreeDoubleWreath),
      IsSymmGenSet S ∧
      IsAmenable TorsionFreeDoubleWreath ∧
      IsCoarseQuotient (leftWordDist S) torsionFreeQuotient ∧
      IsCoarseQuotient (rightWordDist S) torsionFreeQuotient ∧
      (∀ z : ℤ, ∃ x : TorsionFreeDoubleWreath, torsionFreeQuotient x = (z : ℝ)) ∧
      ∃ (hq : IsCocycleBounded torsionFreeQuotient),
        (¬ ∃ u : BoundedFunc TorsionFreeDoubleWreath,
          ∀ s : TorsionFreeDoubleWreath,
            coarseCocycle torsionFreeQuotient hq s = u - leftShift s u) ∧
        (∃ χ : TorsionFreeDoubleWreath →* Multiplicative ℝ, ∃ g : TorsionFreeDoubleWreath,
          Multiplicative.toAdd (χ g) ≠ 0) ∧
        ∃ ν : BoundedFunc TorsionFreeDoubleWreath →ₗ[ℝ] ℝ,
          IsExtremalMean ν ∧
          (∀ s : TorsionFreeDoubleWreath, meanCharacter ν torsionFreeQuotient hq s = 0) ∧
          ∀ R : GNSRepresentation ν,
            let _ : NormedAddCommGroup R.H := R.instNormed
            IsCoboundaryInGNS R (coarseCocycle torsionFreeQuotient hq) ∧
            IsReducedCoboundaryInGNS R (coarseCocycle torsionFreeQuotient hq) ∧
            ‖R.embed (coarseCocycle torsionFreeQuotient hq (dwShift ℤ))‖ ^ 2 = 8 / 9 := by
  sorry

theorem not_mathoverflow_474505 :
    (¬ ∀ (G : Type) [Group G] (S : Finset G), IsSymmGenSet S → IsAmenable G →
      ∀ (q : G → ℝ), IsCoarseQuotient (leftWordDist S) q →
        ∀ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ), IsExtremalMean ν →
          ∀ (R : GNSRepresentation ν), ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq)) ∧
    (¬ ∀ (G : Type) [Group G] (S : Finset G), IsSymmGenSet S → IsAmenable G →
      ∀ (q : G → ℝ), IsCoarseQuotient (rightWordDist S) q →
        ∀ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ), IsExtremalMean ν →
          ∀ (R : GNSRepresentation ν), ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq)) := by
  sorry

theorem lamplighter_invariantMean_law_and_trichotomy (hq : IsCocycleBounded lampQuotient) :
    (∀ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsInvariantMean ν →
      (∀ m : ℤ, ν (lampLevelInd m) = (1 / 2 : ℝ) ^ m.natAbs * ν (lampLevelInd 0)) ∧
      (∀ M : ℕ, ν (lampUpperTail M) = upperEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) ∧
      (∀ M : ℕ, ν (lampLowerTail M) = lowerEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) ∧
      0 ≤ upperEscape ν ∧ 0 ≤ lowerEscape ν ∧
      3 * ν (lampLevelInd 0) + upperEscape ν + lowerEscape ν = 1 ∧
      meanCharacter ν lampQuotient hq lampFlip = 0 ∧
      meanCharacter ν lampQuotient hq lampShift = (upperEscape ν - lowerEscape ν) / 3) ∧
    (∀ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν →
      (ν (lampLevelInd 0) = 1 / 3 ∧ upperEscape ν = 0 ∧ lowerEscape ν = 0 ∧
        meanCharacter ν lampQuotient hq lampShift = 0 ∧
        ∀ R : GNSRepresentation ν, IsCoboundaryInGNS R (coarseCocycle lampQuotient hq)) ∨
      (ν (lampLevelInd 0) = 0 ∧ upperEscape ν = 1 ∧ lowerEscape ν = 0 ∧
        meanCharacter ν lampQuotient hq lampShift = 1 / 3 ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle lampQuotient hq)) ∨
      (ν (lampLevelInd 0) = 0 ∧ upperEscape ν = 0 ∧ lowerEscape ν = 1 ∧
        meanCharacter ν lampQuotient hq lampShift = -(1 / 3) ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle lampQuotient hq))) ∧
    (∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ ν (lampLevelInd 0) = 1 / 3) ∧
    (∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ upperEscape ν = 1) ∧
    (∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ lowerEscape ν = 1) := by
  sorry

theorem dihedralProd_universal_separation :
    ∃ (S : Finset DihedralProd),
      IsSymmGenSet S ∧
      HasQuadraticGrowth S ∧
      IsAmenable DihedralProd ∧
      (∃ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsExtremalMean ν) ∧
      IsCoarseQuotient (leftWordDist S) dihedralQuotient ∧
      IsCoarseQuotient (rightWordDist S) dihedralQuotient ∧
      ∃ hq : IsCocycleBounded dihedralQuotient,
        ∀ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsInvariantMean ν →
          (∀ s : DihedralProd, meanCharacter ν dihedralQuotient hq s = 0) ∧
          ∀ R : GNSRepresentation ν,
            ¬ IsReducedCoboundaryInGNS R (coarseCocycle dihedralQuotient hq) := by
  sorry

theorem quadraticGrowth_unreduced_cohomology_nonzero {G : Type u} [Group G]
    {S : Finset G} (hS : IsSymmGenSet S) (hgrowth : HasQuadraticGrowth S)
    {q : G → ℝ} (hq_cq : IsCoarseQuotient (rightWordDist S) q) (hq : IsCocycleBounded q)
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) (R : GNSRepresentation ν) :
    ¬ IsCoboundaryInGNS R (coarseCocycle q hq) := by
  sorry

theorem abelian_exists_extremal_character_nonzero {G : Type u} [CommGroup G]
    {S : Finset G} (hS : IsSymmGenSet S)
    {q : G → ℝ} (hq_cq : IsCoarseQuotient (leftWordDist S) q) :
    IsAmenable G ∧
    ∃ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ),
      IsExtremalMean ν ∧
      (∃ s ∈ S, meanCharacter ν q hq s ≠ 0) ∧
      ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) := by
  sorry

theorem int_forall_mean_character_nonzero
    {q : Multiplicative ℤ → ℝ}
    (hq_cq : IsCoarseQuotient
      (leftWordDist ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :
        Finset (Multiplicative ℤ))) q) :
    IsSymmGenSet ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :
      Finset (Multiplicative ℤ)) ∧
    ∃ hq : IsCocycleBounded q,
      ∀ ν : BoundedFunc (Multiplicative ℤ) →ₗ[ℝ] ℝ, IsInvariantMean ν →
        meanCharacter ν q hq (Multiplicative.ofAdd 1) ≠ 0 ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) := by
  sorry

end Mathoverflow474505

end
