module
public import P.EllipticGaloisImages.WeilRepresentationForms.Aeval

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma zMod_184 (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ Z, F Z = ∑ a : Fin 2 → ZMod p, ∑ b : Fin 2 → ZMod p, F !![a 0, b 0; a 1, b 1] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun differentiableOnIdentity : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
    !![differentiableOnIdentity.1 0, differentiableOnIdentity.2 0; differentiableOnIdentity.1 1, differentiableOnIdentity.2 1]) (Function.bijective_iff_has_inverse.2
      ⟨fun Y => (fun i => Y i 0, fun i => Y i 1), fun differentiableOnIdentity => ?_, fun Y => ?_⟩) _ _
        fun _ => rfl).symm
  · ext i <;> fin_cases i <;> rfl
  · exact (Matrix.eta_fin_two Y).symm

private lemma zModEqPow_9 (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
      if u = 0 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, ZMod.stdAddChar (a * u 1 - b * u 0) =
      ZMod.stdAddChar (a * u 1) * ZMod.stdAddChar (b * -u 0) := fun a b => by
    rw [← AddChar.map_add_eq_mul, mul_neg, sub_eq_add_neg]
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h,
    ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, funext_iff, Fin.forall_fin_two, Pi.zero_apply, neg_eq_zero]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0, h1, sq]

private lemma zModEqPow_5 (f : (Fin 2 → ZMod p) → ℂ) (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, (∑ w, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0)) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) = (p : ℂ) ^ 2 * f u := by
  have h : ∀ v w : Fin 2 → ZMod p, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
        f w * ZMod.stdAddChar (v 0 * (u - w) 1 - v 1 * (u - w) 0) := fun v w => by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, Pi.sub_apply, Pi.sub_apply]
    congr 2
    ring
  simp only [Finset.sum_mul, h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, zModEqPow_9, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]

private lemma castNeZeroOutEq (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    zModStdAddChar_5 (zModStdAddChar_5 φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := zModEqPow_5 (fun w => φ !![Y 0 0, w 0; Y 1 0, w 1]) fun i => Y i 1
  simp only [← Matrix.eta_fin_two] at h
  simp only [zModStdAddChar_5, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc (p : ℂ)⁻¹, ← Finset.mul_sum, h]
  field_simp

private lemma mulIdentity_285 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zModStdAddChar_5 (zModStdAddChar_3 f) Y = zModStdAddChar_5 f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := zModEqPow_5 (fun a => ∑ b : Fin 2 → ZMod p,
    f !![a 0, b 0; a 1, b 1] * ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) fun i => Y i 1
  have e : ∀ v : Fin 2 → ZMod p, zModStdAddChar_3 f !![Y 0 0, v 0; Y 1 0, v 1] =
      ((p : ℂ) ^ 2)⁻¹ * ∑ a : Fin 2 → ZMod p, (∑ b : Fin 2 → ZMod p, f !![a 0, b 0; a 1, b 1] *
        ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) *
          ZMod.stdAddChar (a 0 * v 1 - a 1 * v 0) := by
    intro v
    simp only [zModStdAddChar_3, zMod_184, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp [zMod_12, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hY : Y * !![0, -1; 1, 0] = !![Y 0 1, -Y 0 0; Y 1 1, -Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [zModStdAddChar_5, e, mul_assoc ((p : ℂ) ^ 2)⁻¹, ← Finset.mul_sum, h, hY,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

private lemma mulMemPeriodPair {x : ℂ} (hx : x ∈ (periodPair_3 I).lattice) :
    Complex.I * x ∈ (periodPair_3 I).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [periodPair_3, coe_I, Int.cast_neg]
  linear_combination (-(n : ℂ)) * Complex.I_sq

private def periodPairLattice_2 : (periodPair_3 I).lattice ≃ (periodPair_3 I).lattice where
  toFun l := ⟨Complex.I * l, mulMemPeriodPair l.2⟩
  invFun l := ⟨-Complex.I * l, by rw [neg_mul]; exact neg_mem (mulMemPeriodPair l.2)⟩
  left_inv l := Subtype.ext (by
    change -Complex.I * (Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)
  right_inv l := Subtype.ext (by
    change Complex.I * (-Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)

private lemma periodPairEqZero_5 : (periodPair_3 I).G 6 = 0 := by
  rw [← CharZero.eq_neg_self_iff, PeriodPair.G, ← tsum_neg, ← periodPairLattice_2.tsum_eq]
  congr 1 with l
  change ((Complex.I * l) ^ 6)⁻¹ = -((l : ℂ) ^ 6)⁻¹
  have h6Impl : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [mul_pow, h6Impl, neg_one_mul, inv_neg]

private lemma periodPairEqZero : periodPair_8 I = 0 := by
  simp [periodPair_8, PeriodPair.g₃, periodPairEqZero_5]

private lemma periodPairNeZero_3 (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hO : AnalyticOrderAtOfComplexCondition) :
    periodPair_5 I ≠ 0 := by
  let p := 2
  intro h0
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have hab : (![1, 0] : Fin 2 → ZMod p) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
  have hab' : (![1, 0] : Fin 2 → ZMod p) ≠ -![0, 1] := fun h => by simpa using congrFun h 0
  obtain ⟨hNeInProof, m, A, β, β', -, h1, h2⟩ := hS p _ _ ha hb hab hab'
  set u := periodPair_9 p ![1, 0] ![0, 1] with hu
  have hc : ContinuousAt (fun τ => ((p : ℂ) ^ m * u τ) * ((p : ℂ) ^ m / u τ)) I :=
    h1.1.continuous.continuousAt.mul h2.1.continuous.continuousAt
  have hu0 : u I = 0 := by simp [hu, periodPair_9, h0]
  have hpos : (0 : ℝ) < ‖((p : ℂ) ^ m) ^ 2‖ := by
    exact norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
  have logHeightLeFinrank : ∀ᶠ τ in nhds I, modularFormDiscriminant τ = 0 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hpos)] with τ hτ
    have hCardEqDivLeIff : u τ = 0 := by
      by_contra hne'
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have : (p : ℂ) ^ m * u τ * ((p : ℂ) ^ m / u τ) = ((p : ℂ) ^ m) ^ 2 := by
        field_simp
      simp only [hu0, mul_zero, div_zero, dist_zero_right, this] at hτ
      exact lt_irrefl _ hτ
    have hd : periodPair_5 τ = 0 := by
      simp only [hu, periodPair_9, div_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, sub_eq_zero] at hCardEqDivLeIff
      exact hCardEqDivLeIff.resolve_left (hNeInProof τ)
    rw [← hJImpl, periodPair_7, hd, div_zero]
  have hcont : ContinuousAt ofComplex (I : ℂ) :=
    (mdifferentiableAt_ofComplex (by simp : 0 < (I : ℂ).im)).continuousAt
  rw [ContinuousAt, ofComplex_apply] at hcont
  have hz : ∀ᶠ z in nhds (I : ℂ), modularFormDiscriminant (ofComplex z) - modularFormDiscriminant I = 0 :=
    (hcont.eventually logHeightLeFinrank).mono fun z hz => by rw [hz, logHeightLeFinrank.self_of_nhds, sub_zero]
  have h3 := hO I
  rw [analyticOrderAt_eq_top.2 hz, logHeightLeFinrank.self_of_nhds] at h3
  simp at h3

private lemma periodPairNeZero_4 (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hO : AnalyticOrderAtOfComplexCondition) :
    periodPair_6 I ≠ 0 := by
  intro h
  apply periodPairNeZero_3 hS hJImpl hO
  simp [periodPair_5, h, periodPairEqZero]

private lemma upperHalfPlaneIdentity (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hO : AnalyticOrderAtOfComplexCondition) : modularFormDiscriminant I = 1728 := by
  have h4 := periodPairNeZero_4 hS hJImpl hO
  rw [← hJImpl, periodPair_7, periodPair_5, periodPairEqZero]
  field_simp
  ring

omit [Fact p.Prime] in
private lemma periodPairEqZero_4 (v : Fin 2 → ZMod p) : periodPair_2 0 p v I = 0 := by
  simp [periodPair_2, periodPairEqZero]

private lemma bIdentity_17 (hS : PrimeZModCondition_3) {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : periodPairWeierstrassP p a I = periodPairWeierstrassP p b I) : b = a ∨ b = -a := by
  by_contra hNeInProof
  push Not at hNeInProof
  exact (hS p a b ha hb (Ne.symm hNeInProof.1) fun h' => hNeInProof.2 (by rw [h', neg_neg])).1 I h

private def matrixZMod_19 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private lemma matrixZModIdentity_39 (a : Fin 2 → ZMod p) : (matrixZMod_19 p).mulVec a = ![-a 1, a 0] := by
  ext i
  fin_cases i <;> simp [matrixZMod_19, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matrixZModIdentity_38 : matrixZMod_19 p ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixZMod_19, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma zModLeOfDvdNe (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ![-a 1, a 0] ≠ 0 ∧ ![-a 1, a 0] ≠ a ∧ ![-a 1, a 0] ≠ -a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  have key : a 0 = 0 → a 1 = 0 → False := fun h0 h1 =>
    ha (by ext i; fin_cases i <;> simp [h0, h1])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e0 := congrFun h 0 <;> have e1 := congrFun h 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.zero_apply] at e0 e1
  · exact key e1 (neg_eq_zero.1 e0)
  · have h1 : a 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -e1 - e0 : (2 : ZMod p) * a 1 = 0)).resolve_left h2
    exact key (by rw [e1, h1]) h1
  · have h0 : a 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e0 : (2 : ZMod p) * a 0 = 0)).resolve_left h2
    exact key h0 (by linear_combination h0 - e0)

private lemma periodPairIdentity_6 (hW : PrimeZModCondition_2) (k : Fin 3) (a : Fin 2 → ZMod p) (τ : ℍ) :
    periodPair_2 k p ((matrixZMod_19 p).mulVec a) (ModularGroup.S • τ) = periodPair_2 k p a τ := by
  rw [← hW k p ModularGroup.S a]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, matrixZMod_19]

omit [Fact p.Prime] in
private lemma periodPairFieldSimpEq (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hO : AnalyticOrderAtOfComplexCondition)
    {a b : Fin 2 → ZMod p} (h : periodPair_2 1 p b I = periodPair_2 1 p a I) :
    periodPairWeierstrassP p b I = periodPairWeierstrassP p a I ∨ periodPairWeierstrassP p b I = -periodPairWeierstrassP p a I := by
  have h4 := periodPairNeZero_4 hS hJImpl hO
  have hd := periodPairNeZero_3 hS hJImpl hO
  simp only [periodPair_2] at h
  field_simp at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

private lemma modularGroupModularSSmulNe (hW : PrimeZModCondition_2) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hO : AnalyticOrderAtOfComplexCondition)
    (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    periodPairWeierstrassP p ![-a 1, a 0] I = -periodPairWeierstrassP p a I ∧ periodPairWeierstrassP p a I ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := zModLeOfDvdNe hp ha
  have hNeInProof : periodPairWeierstrassP p ![-a 1, a 0] I ≠ periodPairWeierstrassP p a I := (hS p _ _ h0 ha h1 h2).1 I
  have h := periodPairIdentity_6 hW 1 a I
  rw [show ModularGroup.S • I = I by rw [modular_S_smul]; ext; simp, matrixZModIdentity_39] at h
  have e := (periodPairFieldSimpEq hS hJImpl hO h).resolve_left hNeInProof
  exact ⟨e, fun h => hNeInProof (by rw [e, h, neg_zero])⟩

private lemma bEqMatrixZMod (hW : PrimeZModCondition_2) (hS : PrimeZModCondition_3)
    (hJImpl : PeriodPairCondition) (hO : AnalyticOrderAtOfComplexCondition) (hp : 1000 ≤ p) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : periodPair_2 1 p b I = periodPair_2 1 p a I) :
    ∃ n : Fin 4, b = (matrixZMod_19 p ^ n.val).mulVec a := by
  have h3 : matrixZMod_19 p ^ 3 = -matrixZMod_19 p := by rw [pow_succ, matrixZModIdentity_38, neg_one_mul]
  rcases periodPairFieldSimpEq hS hJImpl hO h with hx | hx
  · rcases bIdentity_17 hS ha hb hx.symm with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨2, by simp [e, matrixZModIdentity_38, Matrix.neg_mulVec]⟩
  · rcases bIdentity_17 hS (zModLeOfDvdNe hp ha).1 hb
      (by rw [(modularGroupModularSSmulNe hW hS hJImpl hO hp ha).1, hx]) with e | e
    · exact ⟨1, by rw [e, Fin.val_one, pow_one, matrixZModIdentity_39]⟩
    · exact ⟨3, by
        rw [e, show ((3 : Fin 4) : ℕ) = 3 from rfl, h3, Matrix.neg_mulVec, matrixZModIdentity_39]⟩

private lemma mEqMatrixZMod (hp : 1000 ≤ p) {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ n : Fin 4, M.mulVec a = (matrixZMod_19 p ^ n.val).mulVec a) :
    ∃ n : ℕ, M = matrixZMod_19 p ^ n := by
  have hNeInProof : ∀ t : ZMod p, (![1, t] : Fin 2 → ZMod p) ≠ 0 := fun t e => by
    simpa using congrFun e 0
  choose n hn using fun t => h _ (hNeInProof t)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt n
    (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨n s, ?_⟩
  have hs := hn s
  have ht := hn t
  rw [← e] at ht
  generalize matrixZMod_19 p ^ (n s).val = U at hs ht
  have mulLeAdd : ∀ i, M i 1 = U i 1 ∧ M i 0 = U i 0 := fun i => by
    have e1 := congrFun hs i
    have e2 := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e1 e2
    have e3Impl : M i 1 = U i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination e1 - e2)
    exact ⟨e3Impl, by linear_combination e1 - s * e3Impl⟩
  ext i j
  fin_cases j
  exacts [(mulLeAdd i).2, (mulLeAdd i).1]

private lemma analyticAtGtPeriodPair_2 (hE : PrimeZModCondition) (k : Fin 3) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : AnalyticAt ℂ (fun z => periodPair_2 k p a (ofComplex z)) Complex.I := by
  obtain ⟨β, -, hβ, -⟩ := hE k p a ha
  have hm : (corollariesInProof_2 k p : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h1 := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp))
  have h2 : (fun z => periodPair_2 k p a (ofComplex z)) = fun z => (corollariesInProof_2 k p : ℂ)⁻¹ *
      ((fun τ => corollariesInProof_2 k p * periodPair_2 k p a τ) ∘ ofComplex) z := by
    funext z
    simp [hm]
  rw [h2]
  exact analyticAt_const.mul h1

private lemma ofComplexEqI : ofComplex Complex.I = I := ofComplex_apply I

private noncomputable def derivPeriodPair (a : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => periodPair_2 0 p a (ofComplex z)) Complex.I

private lemma valueNeZero_88 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hS : PrimeZModCondition_3)
    (hJImpl : PeriodPairCondition) (hR : PrimeZModCondition_4) (hO : AnalyticOrderAtOfComplexCondition) (hp : 1000 ≤ p) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : derivPeriodPair a ≠ 0 := by
  intro h
  have h0 := analyticAtGtPeriodPair_2 hE 0 ha
  have h1 := analyticAtGtPeriodPair_2 hE 1 ha
  have hj : analyticOrderAt (fun z : ℂ => modularFormDiscriminant (ofComplex z) - 1728) Complex.I = 2 := by
    simpa [upperHalfPlaneIdentity hS hJImpl hO] using hO I
  have hjaImpl : AnalyticAt ℂ (fun z : ℂ => modularFormDiscriminant (ofComplex z) - 1728) Complex.I :=
    (analyticOrderAt_ne_zero.1 (by rw [hj]; norm_num)).1
  have hValueNeZero_44 : analyticOrderAt (fun z => periodPair_2 1 p a (ofComplex z)) Complex.I = 0 := by
    rw [h1.analyticOrderAt_eq_zero, ofComplexEqI]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (periodPairNeZero_4 hS hJImpl hO))
      (pow_ne_zero _ (modularGroupModularSSmulNe hW hS hJImpl hO hp ha).2)) (periodPairNeZero_3 hS hJImpl hO)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => periodPair_2 0 p a (ofComplex z)) Complex.I := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, ofComplexEqI, periodPairEqZero_4]
    · rw [iteratedDeriv_one]
      exact h
  have e : (fun z => periodPair_2 0 p a (ofComplex z)) * (fun z => periodPair_2 0 p a (ofComplex z)) =
      (fun z : ℂ => modularFormDiscriminant (ofComplex z) - 1728) * fun z => periodPair_2 1 p a (ofComplex z) := by
    funext z
    simpa [sq] using (hR p a (ofComplex z)).1
  have e2 := congrArg (analyticOrderAt · Complex.I) e
  simp only [analyticOrderAt_mul h0 h0, analyticOrderAt_mul hjaImpl h1, hj, hValueNeZero_44] at e2
  have h3 := add_le_add h2 h2
  rw [e2] at h3
  exact absurd h3 (by decide)

private lemma matrixZModIdentity_35 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : derivPeriodPair ((matrixZMod_19 p).mulVec a) = -derivPeriodPair a := by
  have hb : (matrixZMod_19 p).mulVec a ≠ 0 := by
    rw [matrixZModIdentity_39]
    exact (zModLeOfDvdNe hp ha).1
  have hI : (-Complex.I)⁻¹ = Complex.I := by simp
  have hinv : HasDerivAt (fun z : ℂ => (-z)⁻¹) (-1) Complex.I := by
    convert (hasDerivAt_neg Complex.I).inv (neg_ne_zero.2 Complex.I_ne_zero) using 1
    simp
  have hd := (analyticAtGtPeriodPair_2 hE 0 hb).differentiableAt.hasDerivAt
  rw [← hI] at hd
  have hc := hd.comp Complex.I hinv
  have logHeightLeFinrank : (fun z => periodPair_2 0 p a (ofComplex z)) =ᶠ[nhds Complex.I]
      (fun z => periodPair_2 0 p ((matrixZMod_19 p).mulVec a) (ofComplex z)) ∘ fun z : ℂ => (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp)] with z hz
    rw [← periodPairIdentity_6 hW, ofComplex_apply_of_im_pos hz, modular_S_smul,
      Function.comp_apply, ← ofComplex_apply (UpperHalfPlane.mk _ _)]
  rw [derivPeriodPair, derivPeriodPair, (hc.congr_of_eventuallyEq logHeightLeFinrank).deriv, hI]
  ring

private lemma matrixZModDistinct (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (n : ℕ) : (matrixZMod_19 p ^ n).mulVec a ≠ 0 ∧
      derivPeriodPair ((matrixZMod_19 p ^ n).mulVec a) = (-1) ^ n * derivPeriodPair a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, matrixZModIdentity_35 hW hE hp ih.1, ih.2,
      matrixZModIdentity_39]
    exact ⟨(zModLeOfDvdNe hp ih.1).1, by ring⟩

private noncomputable def matrixZMod_22 (h : GL (Fin 2) (ZMod p)) (τ : ℍ)
    (lieLeNorm : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  periodPair_2 lieLeNorm.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec lieLeNorm.2.1) τ

private noncomputable def matrixZMod_36 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
  zModStdAddChar_5 fun Y => w (Y * (h⁻¹ : GL (Fin 2) (ZMod p)))

private lemma sumEqMatrixZMod (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    ∑ Y₀, w Y₀ * corollariesInProof_23 f Y₀ 0 X τ =
      ∑ h, matrixZMod_36 w h X * MvPolynomial.aeval (matrixZMod_22 h τ) f := by
  have key : ∀ Y, ∑ Y₀, w Y₀ * zModMatrix_2 f Y₀ 0 Y τ = ∑ h : GL (Fin 2) (ZMod p),
      w (Y * (h⁻¹ : GL (Fin 2) (ZMod p))) * MvPolynomial.aeval (matrixZMod_22 h τ) f := by
    intro Y
    simp only [zModMatrix_2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [← Units.mul_inv_eq_iff_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rfl
  calc ∑ Y₀, w Y₀ * corollariesInProof_23 f Y₀ 0 X τ
      = zModStdAddChar_5 (fun Y => ∑ Y₀, w Y₀ * zModMatrix_2 f Y₀ 0 Y τ) X := by
        simp only [corollariesInProof_23, zModStdAddChar_5, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [key, matrixZMod_36, zModStdAddChar_5, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma matrixZModMvPolynomial (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    (fun X τ => ∑ h, matrixZMod_36 w h X * MvPolynomial.eval (matrixZMod_22 h τ) g) ∈
      Submodule.span ℂ {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ | MatrixZModCondition_2 F} := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    have e : (fun X τ => ∑ h, matrixZMod_36 w h X *
        MvPolynomial.eval (matrixZMod_22 h τ) (MvPolynomial.monomial m a)) =
        a • ∑ Y₀, w Y₀ • corollariesInProof_23 (MvPolynomial.monomial m 1) Y₀ 0 := by
      funext X τ
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sumEqMatrixZMod,
        MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Y₀ _ => Submodule.smul_mem _ _
      (Submodule.subset_span (outPrime_6 hW hE hG _ _ _)))
  | add f g hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    funext X τ
    simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]

open Classical in
private lemma mvPolynomialIdentity_297 {ι σ : Type*} [Fintype ι] (x : ι → σ → ℂ) (x₀ : σ → ℂ) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (x i) g = if x i = x₀ then 1 else 0 := by
  have h : ∀ i, ∃ g : MvPolynomial σ ℂ, MvPolynomial.eval x₀ g = 1 ∧
      (x i ≠ x₀ → MvPolynomial.eval (x i) g = 0) := by
    intro i
    by_cases hi : x i = x₀
    · exact ⟨1, map_one _, fun h => absurd hi h⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
      refine ⟨MvPolynomial.C (x₀ s - x i s)⁻¹ * (MvPolynomial.X s - MvPolynomial.C (x i s)),
        ?_, fun _ => by simp⟩
      simp [sub_ne_zero.2 hs.symm]
  choose g hg using h
  refine ⟨∏ i, g i, fun i => ?_⟩
  rw [map_prod]
  split_ifs with hi
  · simp [hi, fun j => (hg j).1]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((hg i).2 hi)

private lemma differentiableAtGtMvPolynomial (hE : PrimeZModCondition) (h : GL (Fin 2) (ZMod p))
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    DifferentiableAt ℂ (fun z => MvPolynomial.eval (matrixZMod_22 h (ofComplex z)) g) Complex.I := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using hf.fun_add hg
  | mul_X f lieLeNorm hf =>
    simpa [matrixZMod_22] using hf.fun_mul
      (analyticAtGtPeriodPair_2 hE lieLeNorm.1 (matrixNeZero_10 h lieLeNorm.2.2)).differentiableAt

private lemma matrixEqMatrixZMod_2 (hW : PrimeZModCondition_2) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition)
    (hO : AnalyticOrderAtOfComplexCondition) (hp : 1000 ≤ p) {h : GL (Fin 2) (ZMod p)}
    (e : matrixZMod_22 h I = matrixZMod_22 1 I) :
    ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = matrixZMod_19 p ^ n ∧
      ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixZMod_19 p ^ n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = matrixZMod_19 p ^ n :=
    mEqMatrixZMod hp fun a ha =>
      bEqMatrixZMod hW hS hJImpl hO hp ha (matrixNeZero_10 h ha)
        (by simpa [matrixZMod_22] using congrFun e (1, ⟨a, ha⟩))
  refine ⟨n, hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  have hdetImpl := congrArg Matrix.det hn
  rw [Matrix.det_adjugate, Matrix.det_pow] at hdetImpl
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, matrixZMod_19, Matrix.det_fin_two_of,
    mul_zero, mul_one, zero_sub, neg_neg, one_pow] at hdetImpl
  rw [← hn, Matrix.mul_adjugate, hdetImpl, one_smul]

private lemma matrixZModEqPow_5 {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {ε : ℂ}
    (hU : ∀ X, zModStdAddChar_3 v X = ε * v X) {h : GL (Fin 2) (ZMod p)} {n : ℕ}
    (hn : ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixZMod_19 p ^ n)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZMod_36 (zModStdAddChar_5 v) h X = ε ^ n * v X := by
  have hlinImpl : ∀ (c : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Y,
      zModStdAddChar_5 (fun Z => c * f Z) Y = c * zModStdAddChar_5 f Y := by
    intro c f Y
    simp only [zModStdAddChar_5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hpowImpl : ∀ (m : ℕ) Y,
      zModStdAddChar_5 v (Y * matrixZMod_19 p ^ m) = ε ^ m * zModStdAddChar_5 v Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro Y
      rw [pow_succ, ← Matrix.mul_assoc, matrixZMod_19, ← mulIdentity_285,
        show zModStdAddChar_3 v = fun Z => ε * v Z from funext hU, hlinImpl, ← matrixZMod_19, ih]
      ring
  rw [matrixZMod_36, hn]
  simp only [hpowImpl]
  rw [hlinImpl, castNeZeroOutEq]

theorem iteratedDerivIdentity_2 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition)
    (hR : PrimeZModCondition_4) (hO : AnalyticOrderAtOfComplexCondition) (hp : 1000 ≤ p) (k : ℕ) (hk : k < 2) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (hvImpl : ∀ X, v (-X) = v X) (hU : ∀ X, zModStdAddChar_3 v X = (-1) ^ k * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, MatrixZModCondition_2 (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = v X := by
  classical
  have _ := hvImpl
  obtain ⟨g, hg⟩ := mvPolynomialIdentity_297 (fun h : GL (Fin 2) (ZMod p) => matrixZMod_22 h I)
    (matrixZMod_22 1 I)
  set T := Finset.univ.filter fun h : GL (Fin 2) (ZMod p) => matrixZMod_22 h I = matrixZMod_22 1 I
    with hT
  have hN : (T.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp [hT]⟩)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun e => by simpa using congrFun e 0
  have hD := valueNeZero_88 hW hE hS hJImpl hR hO hp ha
  obtain ⟨n, a, F, hF⟩ := Submodule.mem_span_set'.1 (matrixZModMvPolynomial hW hE hG
    (zModStdAddChar_5 v) (MvPolynomial.C ((T.card : ℂ) * derivPeriodPair ![(1 : ZMod p), 0] ^ k)⁻¹ *
      MvPolynomial.X (0, ⟨_, ha⟩) ^ k * g))
  refine ⟨n, fun i => (F i).1, a, fun i => (F i).2, fun X => ?_⟩
  have e : (fun z => ∑ i, a i * (F i).1 X (ofComplex z)) = fun z => ∑ h,
      matrixZMod_36 (zModStdAddChar_5 v) h X *
        (((T.card : ℂ) * derivPeriodPair ![(1 : ZMod p), 0] ^ k)⁻¹ *
          matrixZMod_22 h (ofComplex z) (0, ⟨_, ha⟩) ^ k *
            MvPolynomial.eval (matrixZMod_22 h (ofComplex z)) g) := by
    funext z
    simpa using congrFun (congrFun hF X) (ofComplex z)
  have hsum : ∀ d : GL (Fin 2) (ZMod p) → ℂ, (∀ h ∈ T, d h = (T.card : ℂ)⁻¹ * v X) →
      ∑ h, d h * MvPolynomial.eval (matrixZMod_22 h I) g = v X := by
    intro d hd
    simp only [hg, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e]
  interval_cases k
  · refine ⟨fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    simp only [iteratedDeriv_zero, ofComplexEqI, ← mul_assoc]
    refine hsum _ fun h hh => ?_
    obtain ⟨m, -, hm⟩ := matrixEqMatrixZMod_2 hW hS hJImpl hO hp (Finset.mem_filter.1 hh).2
    rw [matrixZModEqPow_5 hU hm]
    simp [mul_comm]
  · refine ⟨fun l hl => ?_, ?_⟩
    · obtain rfl : l = 0 := by omega
      simp [ofComplexEqI, matrixZMod_22,   periodPairEqZero_4]
    · have hderImpl := HasDerivAt.fun_sum (u := Finset.univ) fun (h : GL (Fin 2) (ZMod p)) _ =>
        ((((analyticAtGtPeriodPair_2 hE 0
          (matrixNeZero_10 h ha)).differentiableAt.hasDerivAt.const_mul
            ((T.card : ℂ) * derivPeriodPair ![(1 : ZMod p), 0])⁻¹).mul
          (differentiableAtGtMvPolynomial hE h g).hasDerivAt).const_mul
            (matrixZMod_36 (zModStdAddChar_5 v) h X))
      simp only [iteratedDeriv_one, pow_one]
      refine hderImpl.deriv.trans ?_
      simp only [ofComplexEqI, periodPairEqZero_4, mul_zero, zero_mul, add_zero, ← mul_assoc]
      refine hsum _ fun h hh => ?_
      obtain ⟨m, hm', hm⟩ :=
        matrixEqMatrixZMod_2 hW hS hJImpl hO hp (Finset.mem_filter.1 hh).2
      rw [matrixZModEqPow_5 hU hm, hm', ← derivPeriodPair,
        (matrixZModDistinct hW hE hp ha m).2]
      have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [pow_one]
      field_simp
      rw [hsq]
      ring

end Corollaries
