import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModPolynomialIdentity
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModEqSingle

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open Matrix PureShimura.L PureShimura.Dt
open PureShimura.TorCondition (castInProof)
open ThetaFunctions (isAlgebraicIff)
theorem cutOutInWeight_2 {n c : ℕ} (H : ∀ (W : CoeffConstantZeroCondition n) X, CutOutInWeightImpl W X → SubmoduleSpanCondition W ((X + 2) ^ c)) : ∀ (V : CoeffConstantZeroCondition n) X, SubmoduleSpanCondition V X → CutOutInWeightImpl V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, inlIdentity_2 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (adjoinEqTop (W := inlIdentity_2 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (zeroLocusGt a ∈ ⨅ x ∈ V, inlIdentity_2 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (adjoinEqTop (W := inlIdentity_2 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open PureShimura.TorCondition (castInProof)
attribute [local irreducible] PureShimuraBounds.A
set_option maxSynthPendingDepth 3
variable {D : Dt}
theorem toBilinLeNorm {n s : ℕ} {M : FlipCondition n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : MatrixMvPolynomialCondition n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem elimGt_9 (ke : PureShimuraBounds.NumberFieldFullCondition.FinrankSubringCondition) {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (sz : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) (t₀ : MatrixMvPolynomialCondition D.n ℤ) (ht : ∀ i, |t₀ i| ≤ submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 35 submoduleInProof_30, ∀ V y (B : ℕ), D.SubSubmoduleCondition V y → SubmoduleSpanCondition V B → ∃ (l : ℤ) (w : MatrixMvPolynomialCondition D.n ℤ), 0 < l ∧ zeroLocusGt w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • zeroLocusGt t₀ - zeroLocusGt w) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (ke (D.n + 1) (PureShimuraBounds.A 1 submoduleInProof_30) (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n submoduleInProof_30 factorialBoundIdentity hn
  replace hb := cutOutInWeight_2 hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ PureShimuraBounds.A 3 submoduleInProof_30, ∀ p : Fin D.n × Fin D.n, max (isKillingDistinct D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (PureShimuraBounds.NumberFieldFullCondition.B.natAbsLeS factorialBoundIdentity sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |isKillingDistinct D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : CoeffConstantZeroCondition (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (inlIdentity_2 (isKillingDistinct D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (zeroLocusGt t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (isKillingDistinct D.L ℚ *ᵥ x) (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : MatrixMvPolynomialCondition (D.n + 1) ℚ) (r : ℤ) (s : MatrixMvPolynomialCondition D.n ℤ), p ⬝ᵥ zeroLocusGt (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ zeroLocusGt s :=
    fun p r s => Fin.sum_univ_succ _
  have valuationSubringInProof_2 : ∀ {n} (u : MatrixMvPolynomialCondition n ℤ), zeroLocusGt (-u) = -zeroLocusGt u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : MatrixMvPolynomialCondition (D.n + 1) ℚ) (s : MatrixMvPolynomialCondition D.n ℤ), p ⬝ᵥ zeroLocusGt (Fin.cons (t₀ ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ s) (-(isKillingDistinct D.L ℤ *ᵥ s))) =
      (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ zeroLocusGt s := fun p s => by
    have mulLeCast : isKillingDistinct D.L ℚ *ᵥ zeroLocusGt s = zeroLocusGt (isKillingDistinct D.L ℤ *ᵥ s) := (TorCondition.castInProof _ _).symm
    have detBound : ∀ u : MatrixMvPolynomialCondition D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = zeroLocusGt t₀ ⬝ᵥ zeroLocusGt u := fun u => by simp [dotProduct, zeroLocusGt]
    rw [e0, mulLeCast, detBound, valuationSubringInProof_2, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have equivPerm := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ s) (-(isKillingDistinct D.L ℤ *ᵥ s))) '' {a | zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(isKillingDistinct D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => valuationLePow (K1 i) q.2
      exact Fin.cases ((valuationLePow K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      adjoinEqTop (W := (inlIdentity_2 (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ)).comap (isKillingDistinct D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, inlInr_2, d⟩, -⟩ := addBound_3 D V y h
  obtain ⟨u, u1, primrecGtUnpair⟩ := d t₀
  obtain ⟨p, p1, p2, p3Impl⟩ : ∃ p : MatrixMvPolynomialCondition (D.n + 1) ℤ, zeroLocusGt p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 inlInr_2.ne' : (N : ℚ) ≠ 0) (adjoinEqTop (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) equivPerm
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (zeroLocusGt u))).2 ⟨u1, primrecGtUnpair⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [valuationSubringInProof_2]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 p3Impl)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) p3Impl))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
attribute [local irreducible] PureShimuraBounds.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem submoduleReplace : PureShimuraBounds.NumberFieldFullCondition.ContainsSpecialLinearSubmodule_2 := fun ke D submoduleInProof_30 factorialBoundIdentity sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -lamNeZero_2 D (isAdicCompleteIdeal (zeroLocusGt t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := elimGt_9 ke factorialBoundIdentity sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := PureShimuraBounds.NumberFieldFullCondition.B.natAbsLeS factorialBoundIdentity sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ PureShimuraBounds.A 5 submoduleInProof_30, ∀ u x, ‖toBilin' (isKillingDistinct D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    toBilinLeNorm fun i j => by
      rw [show isKillingDistinct D.L ℝ i j = (isKillingDistinct D.L ℤ i j : ℤ) by simp [isKillingDistinct], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun V y B κ P h sp derivationSubmodule ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace derivationSubmodule := derivationSubmodule.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp derivationSubmodule ⊢
  obtain ⟨l, w, analyticAtInProof, w1Impl, w2Impl, submoduleExpSym⟩ := pj V y Y h sp
  obtain ⟨m, g, aevalEqZero, g1, -, g2⟩ := linearIndependentMemSubmodule (fun a => zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ Y) (adjoinEqTop sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← hZImpl] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) w1Impl)))
  obtain ⟨ν, n1, n2Impl⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • zeroLocusGt w + ∑ l, (ν l : ℚ) • zeroLocusGt (g l)) P ≠ 0 := by
    by_contra! z
    have := normLePow_3 _ _ derivationSubmodule z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : MatrixMvPolynomialCondition D.n ℤ, ∑ l, (ν l : ℚ) • zeroLocusGt (g l) = zeroLocusGt s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [zeroLocusGt, Finset.sum_apply], fun i =>
      (valuationLePow (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (hZImpl ▸ Nat.mul_le_mul_right _ aevalEqZero))⟩
  have s3Impl : zeroLocusGt s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at n2Impl
  have e : ∀ (k : ℤ) (u : MatrixMvPolynomialCondition D.n ℤ), zeroLocusGt (k • u + s) = (k : ℚ) • zeroLocusGt u + zeroLocusGt s := fun k u => funext fun i => by simp [zeroLocusGt]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -lamNeZero_2 D (isAdicCompleteIdeal (zeroLocusGt (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : isAdicCompleteIdeal (zeroLocusGt (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • isAdicCompleteIdeal (zeroLocusGt t₀) + isAdicCompleteIdeal (zeroLocusGt s) :=
      funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]
    have b1Impl := hA (isAdicCompleteIdeal (zeroLocusGt s)) x
    have b2Impl : ‖isAdicCompleteIdeal (zeroLocusGt s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast]; exact_mod_cast s2 i
    have b3Impl := mul_le_mul_of_nonneg_right (mul_le_mul hK b2Impl (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have b4Impl := h0 x hx
    have pointSubmoduleLePow := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast analyticAtInProof : (1 : ℝ) ≤ l) b4Impl (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at b1Impl
    rw [lamNeZero_2] at pointSubmoduleLePow
    rw [e', lamNeZero_2, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (isAdicCompleteIdeal (zeroLocusGt s) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, x2Impl⟩ := subIffLeY (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ w1Impl) s3Impl) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, w2Impl x hx, smul_zero]
  · refine ⟨_, x, x1, x2Impl, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (submoduleExpSym i) (Int.natCast_nonneg _)
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
