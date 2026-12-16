import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  sumLeMul : IsNonarchimedean ν
def subIffIdeal (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def subringInProof (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def matrixInProof_25 (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def CondSuccCondition (r : ℝ) (P Q : Submodule K (MatrixMvPolynomialCondition n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ Q, subringInProof v s y ∧ subringInProof v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem logBound_12 {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.sumLeMul a b).trans (max_le p q)) (by simpa using h0) h
theorem subringInProof.add {x y : ι → K} (a : subringInProof v r x) (b : subringInProof v r y) : subringInProof v r (x + y) := fun i => (v.sumLeMul _ _).trans (max_le (a i) (b i))
theorem matrixInProof_25.add {A B : Matrix ι κ K} (a : matrixInProof_25 v r A) (b : matrixInProof_25 v r B) : matrixInProof_25 v r (A + B) := fun i => subringInProof.add (a i) (b i)
theorem matrixInProof_25.inlIdentity [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : matrixInProof_25 v r A) (b : subringInProof v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    subringInProof v (r * s) (A *ᵥ x) := fun i => logBound_12 _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem matrixInProof_25.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : matrixInProof_25 v r A) (b : matrixInProof_25 v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    matrixInProof_25 v (r * s) (A * B) := fun i j => a.inlIdentity (x := fun k => B k j) (fun k => b k j) p q i
theorem matrixMatrix_2 : matrixInProof_25 v 1 (1 : FlipCondition n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : MatrixMvPolynomialCondition n K) (i : ℤ) : Submodule K (MatrixMvPolynomialCondition n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : MatrixMvPolynomialCondition n K) (i : ℤ) : Submodule K (MatrixMvPolynomialCondition n K) := ⨆ j ≤ i, wt L h j
def Zd (c : ℕ) (h : MatrixMvPolynomialCondition n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def SubringLamCondition (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (isKillingDistinct L K).det)
def cenImpl (K : Type) [Field K] : Set (FlipCondition n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def comapIffValuation_2 (S : Set (FlipCondition n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def rangeIdentity_2 (x : MatrixMvPolynomialCondition n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | MvPolynomialIsHomogeneousCondition L g}, MvPolynomialIsHomogeneousCondition.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ comapIffValuation_2 (cenImpl L K)
def mvPolynomialInProof_23 (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | matrixInProof_25 v 1 g ∧ matrixInProof_25 v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact matrixInProof_25.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, matrixMatrix_2, fun i j => by simp⟩
def intermediateFieldAlgebraicClosure (h : MatrixMvPolynomialCondition n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | matrixInProof_25 v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := b.2 i x m s p q
    obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := a.2 i y y1Impl s p y2
    refine ⟨z, z1Impl, z2Impl, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact subringInProof.add (one_mul (|r| * s) ▸ a.1.inlIdentity hRLeY one_pos.le (by positivity)) powMemAddSubmonoid⟩⟩,
  matrixMatrix_2, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def Bd (b : ℝ) (g : GL (Fin n) K) : Prop := matrixInProof_25 v b g.1 ∧ matrixInProof_25 v b g⁻¹.1
variable [CharZero K]
def matrixInProof_7 (y : MatrixMvPolynomialCondition n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def subgroupInProof_27 (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, matrixInProof_7 L y g}
def subfieldInProof_2 (c : ℕ) (V : Submodule K (MatrixMvPolynomialCondition n K)) (h : MatrixMvPolynomialCondition n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), subringInProof v r y ∧ matrixInProof_7 L y g
structure PrimrecPrimrecRelCondition (c : ℕ) (e : FlipCondition n K) (h x E F : MatrixMvPolynomialCondition n K) (B : Prop) : Prop where
  powMemIdeal : e * e = e ∧ eᵀ * isKillingDistinct L K = isKillingDistinct L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  cardIdentityEqZero : Zd L c h ∧ Zd L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  subalgebraGt : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def CharZeroCondition_5 (P : ℕ → ℕ → ∀ {n : ℕ} (_ : LieLattice n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : LieLattice n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), SubringLamCondition L v c b → P c C L v b
def FinrankValuationConditionCondition : Prop := CharZeroCondition_5 fun c C n L K _ _ v b => ∀ h, Zd L c h → subringInProof v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  matrixInProof_25 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : MatrixMvPolynomialCondition n K))
def MvPolynomialSubgroupCondition_2 : Prop := CharZeroCondition_5 fun _ C n L K _ _ v b => subgroupInProof_27 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), matrixInProof_7 L y g → MvPolynomialIsHomogeneousCondition L k.1 → matrixInProof_7 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, matrixInProof_7 L y g ∧ matrixInProof_7 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → subringInProof v r y → matrixInProof_25 v (b ^ C * r) (g.1 - 1)
def MvPolynomialSubringCondition_4 : Prop := CharZeroCondition_5 fun c C _ L K _ _ v b => ∀ V h r, Zd L c h → subringInProof v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), subringInProof v r m → ∃ u, subfieldInProof_2 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, subfieldInProof_2 L v c V h r u → u ∈ subgroupInProof_27 L K ∧ matrixInProof_25 v (b ^ C * r) (u.1 - 1) ∧ subfieldInProof_2 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', subfieldInProof_2 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def subalgebraInProof_13 : Prop := CharZeroCondition_5 fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (MatrixMvPolynomialCondition n K)) (I : Set ℤ), Zd L c h → subringInProof v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    CondSuccCondition v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, subfieldInProof_2 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def MvPolynomialSubringCondition_2 : Prop := CharZeroCondition_5 fun c C _ L K _ _ v b => ∀ V h h' r s, Zd L c h → subringInProof v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → Zd L c h' → h' ∈ V → subringInProof v s (h' - h) → b ^ C * r < 1 →
    (∀ i, CondSuccCondition v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', subfieldInProof_2 L v c V h (b ^ C * r) u ∧ subfieldInProof_2 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', subfieldInProof_2 L v c V h r u → subfieldInProof_2 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, CondSuccCondition v (b ^ C * r) (lo L h' i) (lo L h i) ∧ CondSuccCondition v (b ^ C * r) (lo L h i) (lo L h' i)
def SubringCondition_3 : Prop := ∀ n (L : LieLattice n) (K : Type) [Field K] [CharZero K] c (S : Set (MatrixMvPolynomialCondition n K)), (isKillingDistinct L K).det ≠ 0 →
  (∀ a ∈ S, Zd L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def GeneralPositionCountCondition_2 : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], Bd (subIffIdeal l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ mvPolynomialInProof_23 L (subIffIdeal l) (l ^ j)⁻¹
def SubgroupRelIndexCondition : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime]
abbrev SubsemiringDepSubringCondition (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def subgroupInProof_7 (l : ℕ) [Fact l.Prime] : Subgroup (SubsemiringDepSubringCondition n l) := mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖
structure subInProof_13 (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : SubsemiringDepSubringCondition n l) where
  (e₁ e : FlipCondition n ℚ_[l])
  (h h' x E F : MatrixMvPolynomialCondition n ℚ_[l])
  t₀ : SubsemiringDepSubringCondition n l
  ok : SubringLamCondition L (subIffIdeal l) c (l ^ β) ∧ 0 < a
  ty : PrimrecPrimrecRelCondition L c e h x E F B ∧ Zd L c h'
  valuationLePow : (∀ y ∈ [h, h', x], subringInProof (subIffIdeal l) (l ^ β) y) ∧ matrixInProof_25 (subIffIdeal l) (l ^ β) e ∧ matrixInProof_25 (subIffIdeal l) (l ^ β) e₁ ∧ Bd (subIffIdeal l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ cenImpl L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ rangeIdentity_2 h → k ∈ comapIffValuation_2 {δ.1}) ∧
    (k ∈ comapIffValuation_2 {δ.1} → k ∈ rangeIdentity_2 h ⊓ rangeIdentity_2 h') ∧ (B → k ∈ comapIffValuation_2 {w.1} ⊓ rangeIdentity_2 h → k ∈ comapIffValuation_2 {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l} (d : subInProof_13 L l c a β B δ w t)
def subInProof_13.K' : Subgroup (SubsemiringDepSubringCondition n l) := subgroupInProof_7 L l ⊓ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' (l ^ a)⁻¹
def subInProof_13.P (C : ℕ) : Subgroup (SubsemiringDepSubringCondition n l) := mvPolynomialInProof_23 L (subIffIdeal l) (l ^ (C * β))⁻¹ ⊓ comapIffValuation_2 {d.e, w.1} ⊓ rangeIdentity_2 (d.x - d.e *ᵥ d.x) ⊓
  intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h (l ^ (a + C * β))⁻¹ ⊓ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure idealMvPolynomial_2 (K' P : Subgroup (SubsemiringDepSubringCondition n l)) (δ w t : SubsemiringDepSubringCondition n l) (e : FlipCondition n ℚ_[l]) (m I J : ℕ) : Prop where
  subMembership : K' ≤ subgroupInProof_7 L l ∧ P ≤ subgroupInProof_7 L l ∧ mvPolynomialInProof_23 L (subIffIdeal l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ Bd (subIffIdeal l) (l ^ m) t
  differentiableOnIdentity : ∃ 𝒱 : Finset (SubsemiringDepSubringCondition n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ subgroupInProof_7 L l ⊓ comapIffValuation_2 {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ subgroupInProof_27 L ℚ_[l], z⁻¹ * g * k * t ∈ subgroupInProof_7 L l
  sp : ∃ 𝒮 : Finset (SubsemiringDepSubringCondition n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ subgroupInProof_27 L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l → k = k'
end
def ValuationSubringCondition_4 (P : ℕ → ℕ → ∀ {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l},
    subInProof_13 L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : subInProof_13 L l c a β B δ w t), P C C' d
def MatrixLieCondition : Prop := ValuationSubringCondition_4 fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ subgroupInProof_7 L l ⊓ comapIffValuation_2 {δ.1, w.1}, ∃ u,
  subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def MvPolynomialSubgroupCondition_28 : Prop := ValuationSubringCondition_4 fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, idealMvPolynomial_2 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def MvPolynomialSubgroupCondition_23 : Prop := ValuationSubringCondition_4 fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ subgroupInProof_27 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def MvPolynomialSubgroupCondition_34 : Prop := ValuationSubringCondition_4 fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ subgroupInProof_7 L l → Bd (subIffIdeal l) (l ^ (C' * β)) (t⁻¹ * k * t)
def AddSubgroupRowCondition : Prop := ValuationSubringCondition_4 fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1} ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) (↑(u * t) : SubsemiringDepSubringCondition n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (subgroupInProof_7 L l).relIndex S ∧ ∀ s ∈ S, Bd (subIffIdeal l) (l ^ (C' * β)) (t⁻¹ * s * t)
def MvPolynomialCondition_6 : Prop := ValuationSubringCondition_4 fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, idealMvPolynomial_2 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def CharZeroIsAlgClosedCondition_15 : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] (δ w t : SubsemiringDepSubringCondition n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1} →
  Bd (subIffIdeal l) (l ^ m) t → (l = 3 → 0 < m) → idealMvPolynomial_2 L (subgroupInProof_7 L l) (mvPolynomialInProof_23 L (subIffIdeal l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def MvPolynomialSubgroupCondition : Prop := ValuationSubringCondition_4 fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    Bd (subIffIdeal l) (l ^ (4 * a + C' * β)) g ∧ matrixInProof_25 (subIffIdeal l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, subringInProof (subIffIdeal l) 1 y →
      ∃ y' ∈ lo L d.h' 0, subringInProof (subIffIdeal l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → subringInProof (subIffIdeal l) 1 ((k * t)⁻¹.1 *ᵥ y) → subringInProof (subIffIdeal l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end PureShimura.AdicIndexBounds
