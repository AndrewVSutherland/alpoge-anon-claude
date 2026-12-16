module
public import P.VojtaSharpForm.GermDepthBounds.GermCondition2
public import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm
open Fintype (card)

private theorem sizeLeRfl {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L k)
    (hL : L ≤ L₁) (hc : L₁ + dimInProof a k₁ ≤ L + dimInProof a k) : 𝒢.IntermediateFieldValMaskMaskData a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeInProof_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hc) hs)⟩

private theorem aBound (r a : ℕ) : a ≤ logInProof_15 r a := by
  unfold logInProof_15
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem mulLePow_11 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section hbasisInProof_4
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem oneBound_301 (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 

private theorem oneIdentity_471 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact oneBound_301 w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact oneBound_301 w hw y
      _ = w m := one_mul _
  exact le_antisymm (oneBound_301 w hw m) (h4.trans h5)

private theorem powIdentity_1115 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := oneIdentity_471 w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem powIdentity_990 [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := powIdentity_1115 w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := powIdentity_1115 w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have hq0Impl : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ hq0Impl]
  simp

end hbasisInProof_4

private theorem mulInvCancelEqInvOfMulEqOneRightMem {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (valueEqZero_2 z)
  refine ⟨hi, ?_⟩
  have := algebraMapInProof_2 z hx hi
  rw [mul_inv_cancel₀ hx0, valuationEqOne] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem cIdentity {K F : Type} [Field K] [Field F] [CharZero F] (z : Arithmetic.V.PointImpl K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have hRangeNotMem : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [padicValIntIdentity]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := mulInvCancelEqInvOfMulEqOneRightMem z hz hd hRangeNotMem
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [algebraMapInProof_2 z hn hi, hiv, padicValIntIdentity, padicValIntIdentity]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem matrixSubtypeMem {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (hdetImpl : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set MA : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with hCoeffEqMulPos
  have hsub : MA.map z.A.subtype = M := by ext i j; rfl
  have hGenIdentity : MA.map z.φ = M.map z.val := by
    ext i j; exact (evalIdentity_13 z ⟨M i j, hM i j⟩).symm
  have hdetA : z.φ MA.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (MA.map z.φ).det ≠ 0 by rw [hGenIdentity]; exact hdetImpl)
  have hFinrankLeFactorial : (MA.det : K) ∈ z.A := MA.det.2
  have hRangeNotMem : z.val (MA.det : K) ≠ 0 := by rw [evalIdentity_13]; exact hdetA
  obtain ⟨hi, -⟩ := mulInvCancelEqInvOfMulEqOneRightMem z hz hFinrankLeFactorial hRangeNotMem
  have hd0Impl : (MA.det : K) ≠ 0 := by intro h; apply hRangeNotMem; rw [h]; exact valueEqZero_2 z
  have hunit : IsUnit MA.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(MA.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ hd0Impl]
  have hmul : MA * MA⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (MA⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (MA⁻¹).map z.φ = 1 := by
    rw [← hGenIdentity, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (MA⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (MA⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (MA⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [evalIdentity_13]

theorem hbasisUnfold : GermCondition_13 := by
  intro extInProof_5 uniformPoints_4 updateInProof_19 _ finrankInProof_22 hPW F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hsetImpl f _ hfU _ hsatImpl
  obtain ⟨hb2, -, pNat_3, hTopologicalSpaceIdentity, hbasis, hγ, hy, hMulNeMulNeZero_3, -, hjacImpl, -, -⟩ := hsetImpl
  unfold Germ.AbsoluteValueCastCondition_2
  intro w C subringInProof_25 logMax_2 q hq hqa hw hwq ρ hρ hfe
  have hHbasis : 𝒢.s ≤ a' := pNat_3.1
  have hHbasis_2 : a' ≤ L := pNat_3.2.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  set constantCoeffEqAdd := logInProof_15 r a with hsbImpl
  have hPowEqLeSelfPow_70 : constantCoeffEqAdd ≤ constantCoeffEqAdd ^ 2 := Nat.le_self_pow (by norm_num) constantCoeffEqAdd
  have hLeRflIdentity_4 : a ≤ a' := (aBound r a).trans (hPowEqLeSelfPow_70.trans hb2)
  have hbq : constantCoeffEqAdd < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have hvT : ∀ i j, 𝒢.CoeffEvalCondition X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have logNumberField_3 : ∀ i j, 𝒢.CoeffEvalCondition X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have hAddCommIdentity : dimInProof a' 1 ≤ dimInProof a' 2 := dimBound_2 a' (by norm_num)
  have hProdsEqCardImageLe : 2 * dimInProof a' 2 ≤ dimInProof a' 3 := dimBound_6 a' 2
  have hDimEqDimBound_6 : dimInProof a' 3 ≤ dimInProof a' 6 := dimBound_2 a' (by norm_num)
  have c0 : dimInProof a' 0 = 1 := by simp [dimInProof]
  have hDimEqDimPos : 0 < dimInProof a' 1 := dimPos a' 1
  have hLeRflIdentity_16 : 𝒢.IntermediateFieldValMaskMaskData a' X L 2 := sizeLeRfl 𝒢 pNat_3 le_rfl (by omega)
  have hDimIdentity_21 : 𝒢.IntermediateFieldValMaskMaskData a' X (L + dimInProof a' 1) 2 := sizeLeRfl 𝒢 pNat_3 (by omega) (by omega)
  have hDimIdentity_16 : 𝒢.IntermediateFieldValMaskMaskData a' X (L + dimInProof a' 1) 0 := sizeLeRfl 𝒢 pNat_3 (by omega) (by rw [c0]; omega)
  have hLeRflIdentity_19 : 𝒢.IntermediateFieldValMaskMaskData a' X L 3 := sizeLeRfl 𝒢 pNat_3 le_rfl (by omega)
  have hAMembership_2 : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hTopologicalSpaceIdentity.2 l).1.1
  have hToPairIdentity : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (hTopologicalSpaceIdentity.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have hHbasis_6 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((updateInProof_19 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) hLeRflIdentity_16 (hTopologicalSpaceIdentity.2 l).1 (hvT i)).1
  have hHbasis_4 : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((updateInProof_19 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) hLeRflIdentity_16 (hTopologicalSpaceIdentity.2 l).1 (logNumberField_3 i)).1
  have hHbasis_7 : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((updateInProof_19 F 𝒢 a' X (L + dimInProof a' 1)).2.2.2.2.2.1 (f l) (u i) hDimIdentity_21 (hfU.2 l).1
      (fun j => 𝒢.sizedInProof_2 (by omega) le_rfl (by omega) (logNumberField_3 i j))).1
  have hCIdentityIdentity_2 : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (cIdentity 𝒢.z hz c).1
  have hOnePointIdentity_3 : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (cIdentity 𝒢.z hz c).2
  have injectiveInProof_272 : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    mulInvCancelEqInvOfMulEqOneRightMem 𝒢.z hz (hAMembership_2 l) (hToPairIdentity l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    mulInvCancelEqInvOfMulEqOneRightMem 𝒢.z hz (hfA l) (hfv l)
  have hqA : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have hq0Impl : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hLamBound_4 : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, hHbasis_20, hO⟩ := hPW 𝒢.K F 𝒢.z constantCoeffEqAdd q (q * ρ) w hz hq hbq hw hwq hLamBound_4
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have hSumIdentity_22 : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, hFactorialIdentity⟩ := extInProof_5 𝒢.K d
  choose v' hv' using fun i => extInProof_5 𝒢.K (v i)
  have hElimEqBy : ∀ k, 𝒢.CoeffEvalCondition X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (hTopologicalSpaceIdentity.2 (I k)).1
  have hLocGt : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact hMulNeMulNeZero_3 k
  choose ratFunc_6 hcY using hLocGt
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := mulLePow_11 a'
    omega
  have finsuppSingle_53 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded constantCoeffEqAdd P →
      Arithmetic.WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X (size L) P := by
    intro P hP
    have hSizeIdentity_20 : constantCoeffEqAdd ≤ size L := (hPowEqLeSelfPow_70.trans hb2).trans (hHbasis_2.trans (sizeBound_3 L))
    refine ⟨hP.1.trans hSizeIdentity_20, ?_⟩
    calc Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff P ≤ 2 ^ constantCoeffEqAdd := hP.2
      _ ≤ X ^ constantCoeffEqAdd := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) hSizeIdentity_20
  have coeffInProof_61 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, Bounded constantCoeffEqAdd P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (updateInProof_19 F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P hHbasis hHbasis_2 hX hcard
      hElimEqBy (finsuppSingle_53 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have hv0Impl := ((updateInProof_19 F 𝒢 a' X (L + dimInProof a' 1)).2.2.2.2.1 _ hDimIdentity_16 hreg).1 h0
    have hvalImpl : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval ratFunc_6 P : ℚ) : F) := by
      rw [(mvPolynomialIdentity_3 𝒢.z _ (fun k => (hElimEqBy k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ ratFunc_6 := by
        ext k; simp [hcY k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply ratFunc_6 (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval ratFunc_6 P ≠ 0 := by
      intro h; apply hv0Impl; rw [hvalImpl, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := powIdentity_990 w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [hvalImpl]; exact he)).1
  have hNeZeroIffDistinct_4 : 0 ≤ w q := by positivity
  have hEvalEqNorm : ∀ l, 𝒲.CondSuccCondition ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have hHbasis_3 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [hSumIdentity_22]
      have := algebraMapEqSum 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (hCIdentityIdentity_2 _) (hHbasis_7 b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [algebraMapInProof_2 𝒢.z (hCIdentityIdentity_2 _) (hHbasis_7 b l), hOnePointIdentity_3]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem hHbasis_3.1 (hfi l).1
    have hm2Impl : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (hCIdentityIdentity_2 _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem hqA hm2Impl
    have hgvImpl : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (subringInProof_25 l - ρ * e) := by
      rw [algebraMapInProof_2 𝒢.z hqA hm2Impl, padicValNatIdentity, valuationBound_11 𝒢.z hm1 (hCIdentityIdentity_2 _), algebraMapInProof_2 𝒢.z hHbasis_3.1 (hfi l).1,
        hHbasis_3.2, (hfi l).2, hOnePointIdentity_3]
      simp only [subringInProof_25, Matrix.vecMul, dotProduct, Germ.mvPolynomialIffEval, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, hgvImpl, map_mul]
      calc w q * w (subringInProof_25 l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have rEqZero : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, valueEqZero_2]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, hFactorialIdentity]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := hsatImpl v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) coeffInProof_61 hEvalEqNorm
  have hHbasisIdentity : 𝒢.LeadInlCarrier X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => hvT i j⟩
  have isAlgebraicInProof_152 : r ≤ a' := by omega
  have hUt : 𝒢.FieldIdentitySubmatrixCondition a' X L (ξ ∘ I) := ⟨by simpa using isAlgebraicInProof_152, fun k => hTopologicalSpaceIdentity.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := finrankInProof_22 F 𝒢 a' X L (Fin r) (ξ ∘ I) v hLeRflIdentity_19 hUt hHbasisIdentity hjacImpl
  have hOnePointDistinct := hP₀.2.2.1
  have hLinearIndependentEqBy_19 : LinearIndependent F (𝒢.mvPolynomialIffEval v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* matrixInProof_80 (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.mvPolynomialIffEval v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.mvPolynomialIffEval, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, matrixInProof_80, Matrix.of_apply, Germ.mvPolynomialIffEval,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hOnePointDistinct h0) i
  obtain ⟨J, hUniformPoints_5, hUniformPoints_7⟩ := uniformPoints_4 F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.mvPolynomialIffEval v ξ) hToPairIdentity hLinearIndependentEqBy_19
  set addCasesSym : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with maximalIdealValuation_2
  have hMulMemIdentity_8 : ∀ i l, addCasesSym i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (hHbasis_6 i l) (injectiveInProof_272 l).1
  have hHbasis_11 : ∀ i l, 𝒢.z.val (addCasesSym i l) = 𝒢.mvPolynomialIffEval v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [maximalIdealValuation_2, Matrix.of_apply]
    rw [algebraMapInProof_2 𝒢.z (hHbasis_6 i l) (injectiveInProof_272 l).1, (injectiveInProof_272 l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := addCasesSym.submatrix id J with hM
  have hCoeffEqMulPos : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => hMulMemIdentity_8 i (J k)
  have hToRingHomEqPolynomial : M.map 𝒢.z.val = matrixInProof_80 (fun l => 𝒢.z.val (ξ l)) (𝒢.mvPolynomialIffEval v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, matrixInProof_80, Matrix.of_apply]
    exact hHbasis_11 i (J k)
  have hDetDistinct_13 : (M.map 𝒢.z.val).det ≠ 0 := hToRingHomEqPolynomial ▸ hUniformPoints_5
  obtain ⟨hHbasis_22, hHbasis_19⟩ := matrixSubtypeMem 𝒢.z hz M hCoeffEqMulPos hDetDistinct_13
  have hDetDistinct_14 : M.det ≠ 0 := by
    intro h
    have := (detEqMatrix 𝒢.z M hCoeffEqMulPos).2
    rw [h, valueEqZero_2] at this
    exact hDetDistinct_13 this.symm
  have boundedDegree_139 : IsUnit M.det := isUnit_iff_ne_zero.mpr hDetDistinct_14
  have hFderivIdentity_2 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [hSumIdentity_22]
    have := algebraMapEqSum 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (hCIdentityIdentity_2 _) (hHbasis_4 b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [algebraMapInProof_2 𝒢.z (hCIdentityIdentity_2 _) (hHbasis_4 b l), hOnePointIdentity_3]
  have hMulEqMulMem_2 : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (hFderivIdentity_2 l).1 (injectiveInProof_272 l).1
  choose analyticAtEqFderivGt hbasisInProof_3 using fun l => hHbasis_20 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((analyticAtEqFderivGt (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * addCasesSym i l with hG
  set matrixInProof_2 : Matrix (Fin r) ι 𝒢.K := M⁻¹ * addCasesSym with hMatrixBound_9
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (hCIdentityIdentity_2 _) (𝒢.z.A.mul_mem hqA (hMulEqMulMem_2 _))
  have hHbasis_10 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (hHbasis_22 k i)
  have encodeInProof_10 : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem hqA (hMulEqMulMem_2 l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (hHbasis_10 i) (hMulMemIdentity_8 i l))
  have hNoetherian : ∀ k l, matrixInProof_2 k l ∈ 𝒢.z.A := fun k l => by
    rw [hMatrixBound_9, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (hHbasis_22 k i) (hMulMemIdentity_8 i l)
  have aevalInProof_81 : ∀ k l, 𝒢.z.val (matrixInProof_2 k l) =
      ((matrixInProof_80 (fun l => 𝒢.z.val (ξ l)) (𝒢.mvPolynomialIffEval v ξ) J)⁻¹ * 𝒢.mvPolynomialIffEval v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := algebraMapEqSum 𝒢.z Finset.univ (fun i => M⁻¹ k i * addCasesSym i l)
      (fun i _ => 𝒢.z.A.mul_mem (hHbasis_22 k i) (hMulMemIdentity_8 i l))
    rw [hMatrixBound_9, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← hToRingHomEqPolynomial, ← hHbasis_19]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraMapInProof_2 𝒢.z (hHbasis_22 k i) (hMulMemIdentity_8 i l), hHbasis_11, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (matrixInProof_2 k l) ∈ O := fun k l =>
    ((hO _ (hNoetherian k l)).1).mp (by rw [aevalInProof_81]; exact hUniformPoints_7 k l)
  have extInProof_27 : addCasesSym = M * matrixInProof_2 := by
    rw [hMatrixBound_9, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ boundedDegree_139, Matrix.one_mul]
  have hHbasis_8 : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ boundedDegree_139, Matrix.vecMul_one]
  have hGLeJ : ∀ k, G (J k) = ((analyticAtEqFderivGt (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * addCasesSym i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, hHbasis_8, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have hEqInProof_36 : ∀ l, 𝒢.z.val (G l) = q * logMax_2 C' l := by
    intro l
    have hs := algebraMapEqSum 𝒢.z Finset.univ (fun i => c₀ i * addCasesSym i l)
      (fun i _ => 𝒢.z.A.mul_mem (hHbasis_10 i) (hMulMemIdentity_8 i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.mvPolynomialIffEval v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [addNePadicValRat 𝒢.z (𝒢.z.A.mul_mem hqA (hMulEqMulMem_2 l)) hs.1, algebraMapInProof_2 𝒢.z hqA (hMulEqMulMem_2 l), padicValNatIdentity,
        algebraMapInProof_2 𝒢.z (hFderivIdentity_2 l).1 (injectiveInProof_272 l).1, (injectiveInProof_272 l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [algebraMapInProof_2 𝒢.z (hHbasis_10 i) (hMulMemIdentity_8 i l), hHbasis_11]
    rw [e1, (hFderivIdentity_2 l).2]
    simp only [logMax_2, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.mvPolynomialIffEval, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hHbasis_12 : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply hToPairIdentity l; rw [h, valueEqZero_2]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have hclImpl : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (hHbasis_12 l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have hHbasis_5 : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (addCasesSym i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', hFactorialIdentity, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [maximalIdealValuation_2, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have hSumIdentity_15 : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (addCasesSym i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (addCasesSym i l) := by
    intro l
    rw [hHbasis_5, hSumIdentity_15]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have hIdealIdentity_13 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = addCasesSym i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), hGLeJ k, map_ratCast, ← hbasisInProof_3 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (addCasesSym i l) = ∑ k, η (J k) * ι' (matrixInProof_2 k l) := by
    intro l
    have h1 : ∀ i, addCasesSym i l = ∑ k, M i k * matrixInProof_2 k l := fun i => by
      rw [extInProof_27, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← hIdealIdentity_13, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmainImpl : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (matrixInProof_2 k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have hsmImpl : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (matrixInProof_2 k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (matrixInProof_2 k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (matrixInProof_2 k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (hclImpl (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (matrixInProof_2 k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (matrixInProof_2 k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (hclImpl l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← hEqInProof_36 l, (hO _ (encodeInProof_10 l)).1, hmainImpl l]
    exact O.add_mem _ _ (𝒲.integral _ (hclImpl l).1) (O.mem_of_valuation_le_one _ (hsmImpl l).le)
  · intro e he
    have hch := ((hO (ξ l) (hAMembership_2 l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (encodeInProof_10 l) (hCIdentityIdentity_2 _)
    have hv2Impl : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (logMax_2 C' l - ρ * e) := by
      rw [valuationBound_11 𝒢.z (encodeInProof_10 l) (hCIdentityIdentity_2 _), hEqInProof_36, hOnePointIdentity_3]
      push_cast
      ring
    rw [← hv2Impl, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, hmainImpl l]
    simpa using hsmImpl l

end Arithmetic.V.SharpForm
