module
public import P.ThetaIntegralModels.JacobianMinorPatches.FractionRingRedCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.ScaleMapMatrix

public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MinorPatches IsNoetherianRingCharZeroCondition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}

private theorem powEqZero_40 {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem algebraMapNeScale {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : GenData F B) (a : Fin g) :
    algebraMap B K (π.expBound a) ≠ 0 ∧ F.scale (algebraMap B K (π.expBound a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.integerInProof_2 + g * F.naturalInProof_5) *
        algebraMap B K (π.expBound a) := by
  have hm : algebraMap B K (π.denCoord.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.evalIdentity_15, ← IsScalarTower.algebraMap_apply]
  unfold GenData.expBound arithmeticAbelianHeights_10
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (scaleMapMatrix R K g F B π).1 π.base⟩
    have := π.isUnitDenCoord.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem valueNeZero_487 {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : GenData F B) (hg : 0 < g) (hc : F.naturalInProof_5 = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (scaleMapMatrix R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.isUnitDenCoord.map (algebraMap B K)
  rw [π.evalIdentity_15, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem derivationMemDegree {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : GenData F B) {𝒟 : OrderCoordCarrier F B T}
    (hs : π.BaseAlgebraMapCondition 𝒟) {Γ : 𝒟.DegreeAlgebraMapMemAlgebraMapOnFun} (hΓ : ScaleAlgebraMapCondition_2 Γ) (hg : 0 < g)
    (hc : F.naturalInProof_5 = 1) (a : Fin g) {d : ℤ} {v : submoduleLeSum B F.coord} (hvImpl : v ∈ Γ.degree d) :
    𝒟.derivationInProof_7 a v ∈ Γ.degree (d + integerNatural F a) := by
  rw [hΓ.2] at hvImpl ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have hscImpl := (scaleMapMatrix R K g F B π).2 π.base a (v : K)
  rw [hvImpl, Derivation.leibniz, powEqZero_40, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (algebraMapNeScale π a).2] at hscImpl
  have h2 := valueNeZero_487 π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (algebraMapNeScale π a).1)
  rw [hscImpl]
  simp only [← zpow_natCast]
  have hexpImpl : (2 : K) ^ ((F.integerInProof_2 + (g - 1) * F.naturalInProof_5 : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.integerInProof_2 + g * F.naturalInProof_5 : ℕ)) : ℤ) *
        2 ^ (d + integerNatural F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold integerNatural
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.expBound a) * ((𝒟.derivationInProof_7 a v : submoduleLeSum B F.coord) : K)) * hexpImpl

private theorem sumIdentity_828 {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem algebraMapIdentity_636 {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.NumberFieldFinrankCondition k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem algebraCardIdentity_2 (P : RedAlgebraAlgebraMapEqData ρ h (FractionRing ρ.Red)) (Γ : P.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun)
    (hΓ : letI := P.algebra; ScaleAlgebraMapCondition_2 (𝒟 := P.subgroupGtArithmeticAction) Γ) (hg : 0 < g)
    (hc : F.naturalInProof_5 = 1) (t : kˣ) (φ : P.cardIdentity.ModelRedGradeData Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ integerNatural F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ integerNatural F a)) •
        P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a v) := by
    intro v
    have hvImpl : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.hAddSubgroupEqTop]; trivial
    induction hvImpl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.hFieldEqMatrix b (P.cardIdentity.subgroupGtArithmeticAction.red x)
      have hfr : ∀ a, P.cardIdentity.subgroupGtArithmeticAction.field a (P.cardIdentity.subgroupGtArithmeticAction.red x) =
          P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a x) := fun a => P.cardIdentity.subgroupGtArithmeticAction.hFieldEqRed a x
      rw [φ.hDegreeMembership d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.cardIdentity.subgroupGtArithmeticAction.field a (P.cardIdentity.subgroupGtArithmeticAction.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + integerNatural F a)) •
            P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a x)) := fun a _ => by
        rw [hfr, φ.hDegreeMembership _ _ (by
          letI := P.algebra
          exact derivationMemDegree P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have hAlgebraMapFractionRing : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 b x)) := by
            rw [smul_smul, hAlgebraMapFractionRing, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ integerNatural F a)) * hAlgebraMapFractionRing
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a (x + y)) =
          P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a x) + P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.cardIdentity.subgroupGtArithmeticAction.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.cardIdentity.subgroupGtArithmeticAction.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.cardIdentity.subgroupGtArithmeticAction.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.cardIdentity.subgroupGtArithmeticAction.dual P.cardIdentity.subgroupGtArithmeticAction.origin a
  have hred : ∀ a' : Fin g, ∑ i, P.cardIdentity.subgroupGtArithmeticAction.red (u i) * P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    sumIdentity_828 P.cardIdentity.subgroupGtArithmeticAction.red u _ _ (hw a')
  apply P.cardIdentity.subgroupGtArithmeticAction.injective
  refine (algebraMapIdentity_636 (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ integerNatural F a'))
    (fun a' i => P.cardIdentity.subgroupGtArithmeticAction.red (P.cardIdentity.subgroupGtArithmeticAction.derivationInProof_7 a' (w i))) (fun i => P.cardIdentity.subgroupGtArithmeticAction.red (u i))
    a b hred fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.cardIdentity.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.cardIdentity.Total).map_zero.symm

private theorem mvPolynomialEqAlgebraMap_38 (P : RedAlgebraAlgebraMapEqData ρ h (FractionRing ρ.Red))
    {Γ : P.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun} {t : kˣ} (φ : P.cardIdentity.ModelRedGradeData Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.mvPolynomialInProof_36 (P.cardIdentity.subgroupGtArithmeticAction.base (algebraMap R (localizationAwayMap K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.cardIdentity.subgroupGtArithmeticAction.base (algebraMap R (localizationAwayMap K h) r) := by
  letI := P.algebra
  have hb : P.cardIdentity.subgroupGtArithmeticAction.base (algebraMap R (localizationAwayMap K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.subgroupGtArithmeticAction.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have hcoImpl := φ.hMvPolynomialEqCoord (ρ.red r)
  rw [φ.hGradeEqPow n _ (ρ.hRedMemGrade n r hr)] at hcoImpl
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at hcoImpl
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at hcoImpl
  | erw [map_smul, Algebra.smul_def] at hcoImpl
  exact hcoImpl

private theorem mvPolynomialEqAlgebraMap_36 {E : Type} (ι : E → F.carrierInProof_4)
    (P : RedAlgebraAlgebraMapEqData ρ h (FractionRing ρ.Red)) {Γ : P.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun} {t : kˣ}
    (φ : P.cardIdentity.ModelRedGradeData Γ t) (e : E) (a : Fin g) :
    φ.mvPolynomialInProof_36 (P.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.integerInProof_2 + g * F.naturalInProof_5 else 0)) *
        P.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e a) := by
  have hM := mvPolynomialEqAlgebraMap_38 P φ
    ((scaleMapMatrix R K g F (localizationAwayMap K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold algebraMapMinor GenData.expBound arithmeticAbelianHeights_10
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.isUnitDenCoord
    rw [P.patch.evalIdentity_15] at hu ⊢
    have hW := mvPolynomialEqAlgebraMap_38 P φ ((scaleMapMatrix R K g F (localizationAwayMap K h) P.patch).1 P.patch.base)
    have hXY : P.cardIdentity.subgroupGtArithmeticAction.base (Ring.inverse (algebraMap R (localizationAwayMap K h) (F.minor P.patch.base))) *
        P.cardIdentity.subgroupGtArithmeticAction.base (algebraMap R (localizationAwayMap K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.integerInProof_2 + g * F.naturalInProof_5)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.cardIdentity.subgroupGtArithmeticAction.base (algebraMap R (localizationAwayMap K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have hPrimrecSuccEqZero_7 := congrArg φ.mvPolynomialInProof_36 hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at hPrimrecSuccEqZero_7
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left hPrimrecSuccEqZero_7, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem posMatrix : FractionRingRedCondition := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-integerNatural F a)) := fun a => by
    rw [← algebraCardIdentity_2 P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -integerNatural F i +
      (((if (i : ℕ) = 0 then F.integerInProof_2 + g * F.naturalInProof_5 else 0 : ℕ)) : ℤ) = 1 := by
    unfold integerNatural
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.mvPolynomialInProof_36 (P.cardIdentity.subgroupGtArithmeticAction.base (algebraMapMinor P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, mvPolynomialEqAlgebraMap_36 ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end Arithmetic.AbelianHeights.ThetaNullHeight
