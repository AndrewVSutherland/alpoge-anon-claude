import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.ModularGroupAction.IndepCondition2
import P.EllipticTranscendence.ModularGroupAction.IdealCondition
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.IdealConditionHyNPos
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.IdealCondition
import P.EllipticTranscendence.PeriodLattices.Matrix
import P.EllipticTranscendence.PeriodLattices.AlgebraicNumbersHcomap
import P.EllipticTranscendence.ModularGroupAction.IffHu
import P.EllipticTranscendence.PeriodLattices.AevalTower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

open MvPolynomial

noncomputable section

theorem discriminantIdentity_2 {z : ℂ} (h : 0 < z.im) : UnlikelyIntersections.upperHalfPlaneOfComplex z = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex z := by
  rw [UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos h, JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.unfoldUpperHalfPlaneEq_2 (show z ∈ JInvariantUnlikelyIntersections.HsInProof from h)]

theorem iooCarrierMemCountable_2 (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (hnc : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : UnlikelyIntersections.Z.IooCarrier | z s ∈ C}.Countable := by
  have e : {s : UnlikelyIntersections.Z.IooCarrier | z s ∈ C} =
      ⋃ c ∈ C, {s : UnlikelyIntersections.Z.IooCarrier | (z - algebraMap ℂ (UnlikelyIntersections.Z.IooCarrier → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => h3bImpl _ ?_ ?_
  · exact UnlikelyIntersections.Z.subringInProof_2.sub_mem hzAImpl (UnlikelyIntersections.Z.subringInProof_2.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem countableIdentity_6 (a : ℂ) : {u : ℂ | u ∈ JInvariantUnlikelyIntersections.HsInProof ∧ JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex u = a}.Countable := by
  have := JInvariantUnlikelyIntersections.C.ZeroNsmulMaxSynthPendingDepthTheory.countableMatrix
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ JInvariantUnlikelyIntersections.HsInProof ∧ JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex u = a} with h | ⟨u0, hu0, hjaImpl⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, hjuImpl⟩
    obtain ⟨γ, hγ⟩ := JInvariantUnlikelyIntersections.J.periodPair_11 ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.unfoldUpperHalfPlaneEq_2 hu0, ← JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.unfoldUpperHalfPlaneEq_2 hu, hjaImpl, hjuImpl])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem iooCarrierMemCountable (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : UnlikelyIntersections.Z.IooCarrier | JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s) ∈ B}.Countable := by
  refine (iooCarrierMemCountable_2 h3bImpl hzAImpl hnc (hB.biUnion fun a _ => countableIdentity_6 a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem notUnivIooCarrier : ¬ (Set.univ : Set UnlikelyIntersections.Z.IooCarrier).Countable := by
  intro h
  have h1 : Countable UnlikelyIntersections.Z.IooCarrier := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk UnlikelyIntersections.Z.IooCarrier ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem existsCountable {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem differentiableAtGtMvPolynomial_2 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem infiniteInProof_5 : JInvariantUnlikelyIntersections.HsInProof.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

namespace UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

open MvPolynomial

noncomputable section

theorem mvPolynomialIdentity_408 {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem ringKrullDimLeOne (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have h6Impl := WithBot.coe_le_coe.mp h5
      simp at h6Impl
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have h6Impl := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast h6Impl
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem mvPolynomialIff_13 (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : JInvariantUnlikelyIntersections.MvPolynomialPolynomialConstBallData 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := JInvariantUnlikelyIntersections.E.isNoetherianNoetherian ℂ 2 (Ideal.span {f}) hp (ringKrullDimLeOne f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [JInvariantUnlikelyIntersections.MvPolynomialPolynomialConstBallData.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [mvPolynomialIdentity_408] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [mvPolynomialIdentity_408, map_mul, hx, mul_zero]

theorem aevalAevalEqEvalEval (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : UnlikelyIntersections.Z.IooCarrier → Fin 2 → ℂ)
    (mvPolynomialEval_42 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, hfsImpl, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set UnlikelyIntersections.Z.IooCarrier) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact mvPolynomialEval_42 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := existsCountable notUnivIooCarrier (Finset.countable_toSet _) _ hsub
  exact ⟨f, hfsImpl f (by simpa using hf), hfc⟩

def mvPolynomialInProof_561 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def mvPolynomialEqMul_8 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def mvPolynomialInProof_868 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (mvPolynomialInProof_561 γ k ^ m k * mvPolynomialEqMul_8 γ k ^ (H.degreeOf k - m k))

theorem mvPolynomialEqDegreeOf (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (hvImpl : ∀ k, v k ∈ JInvariantUnlikelyIntersections.HsInProof) :
    MvPolynomial.eval v (mvPolynomialInProof_868 γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (JInvariantUnlikelyIntersections.arithmeticActionImpl γ v) H := by
  rw [MvPolynomial.eval_eq' (JInvariantUnlikelyIntersections.arithmeticActionImpl γ v) H, Finset.mul_sum]
  simp only [mvPolynomialInProof_868, mvPolynomialInProof_561, mvPolynomialEqMul_8, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.denNeZero (γ k) (hvImpl k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [JInvariantUnlikelyIntersections.arithmeticActionImpl, JInvariantUnlikelyIntersections.algebraMapInProof_7]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem algebraMapEqT_5 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ JInvariantUnlikelyIntersections.HsInProof) :
    JInvariantUnlikelyIntersections.algebraMapInProof_7 γ (JInvariantUnlikelyIntersections.algebraMapInProof_7 γ⁻¹ t) = t := by
  have h1 := JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane γ⁻¹ ⟨t, ht⟩
  have h2 := JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem mvPolynomialNeZero_71 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : mvPolynomialInProof_868 γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => JInvariantUnlikelyIntersections.HsInProof) (fun _ => infiniteInProof_5) fun t ht => ?_
  have ht' : ∀ k, t k ∈ JInvariantUnlikelyIntersections.HsInProof := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => JInvariantUnlikelyIntersections.algebraMapInProof_7 (γ k)⁻¹ (t k)
  have hvImpl : ∀ k, v k ∈ JInvariantUnlikelyIntersections.HsInProof := fun k => JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.algebraMapMembership_16 _ (ht' k)
  have hact : JInvariantUnlikelyIntersections.arithmeticActionImpl γ v = t := funext fun k => algebraMapEqT_5 (γ k) (ht' k)
  have e := mvPolynomialEqDegreeOf γ H v hvImpl
  rw [hQ, map_zero, hact] at e
  have hprodImpl : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.denNeZero (γ k) (hvImpl k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left hprodImpl)

end

end UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

namespace UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

open MvPolynomial

noncomputable section

abbrev AlgebraicNumbersIsCMCondition : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem isOpenInProof_14 : IsOpen JInvariantUnlikelyIntersections.HsInProof := isOpen_lt continuous_const Complex.continuous_im

theorem aEqAlgebraMap {a b : ℂ} (ha : a ∈ JInvariantUnlikelyIntersections.HsInProof) (hb : b ∈ JInvariantUnlikelyIntersections.HsInProof) (h : JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex a = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = JInvariantUnlikelyIntersections.algebraMapInProof_7 g b := by
  obtain ⟨γ, hγ⟩ := JInvariantUnlikelyIntersections.J.periodPair_11 ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.unfoldUpperHalfPlaneEq_2 hb, ← JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.unfoldUpperHalfPlaneEq_2 ha, h])
  refine ⟨γ, ?_⟩
  rw [JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane γ ⟨b, hb⟩, ← hγ]

theorem detConditionAlgebraMap (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ JInvariantUnlikelyIntersections.HsInProof) :
    JInvariantUnlikelyIntersections.DetCondition (γ : AlgebraicNumbersIsCMCondition) a (JInvariantUnlikelyIntersections.algebraMapInProof_7 γ a) := by
  have := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.propImPos γ ⟨a, ha⟩
  rwa [← JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane] at this

theorem mvPolynomialNotMemIdeal (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z w : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (hwA : w ∈ UnlikelyIntersections.Z.subringInProof_2) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (iooCarrier_7 : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, z s ≠ z s') (iooCarrier_8 : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] f = 0 →
      ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (iooCarrierMemCountable h3bImpl hzAImpl hz iooCarrier_7 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (iooCarrierMemCountable h3bImpl hwA hw iooCarrier_8 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem matrixEqArithmeticAction_4 (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z w : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (iooCarrier_7 : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : JInvariantUnlikelyIntersections.MvPolynomialPolynomialConstBallData 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] f = 0}.Countable) :
    ∃ β : JInvariantUnlikelyIntersections.cardCharZero 2, JInvariantUnlikelyIntersections.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ JInvariantUnlikelyIntersections.R, ![z s, w s] = JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)}.Countable := by
  obtain ⟨𝓑, hIdealCondition, hIdealCondition_2, valueEqZero_27, hV0, hcov⟩ := JInvariantUnlikelyIntersections.P.idealCondition_5 2 C hS
  have := JInvariantUnlikelyIntersections.C.ZeroNsmulMaxSynthPendingDepthTheory.countableMatrix
  set A := {s | MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] f = 0} with hAEqAdd
  set notInPrime := {s : UnlikelyIntersections.Z.IooCarrier | JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' valueEqZero_27} with notInPrimeIooCarrier
  have hBad : notInPrime.Countable := iooCarrierMemCountable h3bImpl hzAImpl hz iooCarrier_7 ((hV0.image _).countable)
  have hA' : ¬ (A \ notInPrime).Countable := by
    intro h
    refine hA ((h.union hBad).mono fun s hs => ?_)
    by_cases hb : s ∈ notInPrime
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    hIdealCondition.countable.prod Set.countable_univ
  have hsub : A \ notInPrime ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ JInvariantUnlikelyIntersections.R, ![z s, w s] = JInvariantUnlikelyIntersections.arithmeticActionImpl p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have hzzImpl : ∀ k : Fin 2, ![z s, w s] k ∈ JInvariantUnlikelyIntersections.HsInProof := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = JInvariantUnlikelyIntersections.algebraMapInProof_7 g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply aEqAlgebraMap (hzzImpl k) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem β (JInvariantUnlikelyIntersections.rInclusion hu) k)
        fin_cases k
        · simpa [JInvariantUnlikelyIntersections.ballInProof] using e.symm
        · simpa [JInvariantUnlikelyIntersections.ballInProof] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := existsCountable hA' hI _ hsub
  exact ⟨β, hIdealCondition_2 β hβ, γ, hc⟩

theorem iooCarrierEqArithmeticAction (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z w : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (iooCarrier_7 : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, z s ≠ z s') (β : JInvariantUnlikelyIntersections.cardCharZero 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ JInvariantUnlikelyIntersections.R, ![z s, w s] = JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)}.Countable) :
    ¬ {u | u ∈ JInvariantUnlikelyIntersections.R ∧ ∃ s : UnlikelyIntersections.Z.IooCarrier, ![z s, w s] = JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => iooCarrierMemCountable_2 h3bImpl hzAImpl iooCarrier_7
    (Set.countable_singleton (JInvariantUnlikelyIntersections.algebraMapInProof_7 (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [JInvariantUnlikelyIntersections.arithmeticActionImpl] using this

theorem notIndepUniv (β : JInvariantUnlikelyIntersections.cardCharZero 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (hUInclusion : U ⊆ JInvariantUnlikelyIntersections.R) (mvPolynomialEval_44 : ∀ u ∈ U, MvPolynomial.eval (JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)) H = 0) :
    ¬ JInvariantUnlikelyIntersections.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, MvPolynomial.eval (β.β u) (mvPolynomialInProof_868 γ H) = 0 := by
    refine JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.valueEqZero_483 ?_ (hUInclusion.trans JInvariantUnlikelyIntersections.rInclusion) hU ?_
    · intro u hu
      exact (differentiableAtGtMvPolynomial_2 _ fun k => JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.differentiableAtGt_6 β hu k).differentiableWithinAt
    · intro u hu
      rw [mvPolynomialEqDegreeOf γ H _ (fun k => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem β (JInvariantUnlikelyIntersections.rInclusion (hUInclusion hu)) k),
        mvPolynomialEval_44 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (mvPolynomialInProof_868 γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact mvPolynomialNeZero_71 γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def specialLinearGroup_6 (g : AlgebraicNumbersIsCMCondition) : AlgebraicNumbersIsCMCondition := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem detCondition_5 {g : AlgebraicNumbersIsCMCondition} {a b : ℂ} (h : JInvariantUnlikelyIntersections.DetCondition g a b) : JInvariantUnlikelyIntersections.DetCondition (specialLinearGroup_6 g) b a := by
  have hd : (specialLinearGroup_6 g).det = g.det := by
    simp [specialLinearGroup_6, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [specialLinearGroup_6, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem detConditionMembership (C : JInvariantUnlikelyIntersections.MvPolynomialPolynomialConstBallData 2) (hS : ∀ k, k ∈ C.S) (β : JInvariantUnlikelyIntersections.cardCharZero 2) (hβ : JInvariantUnlikelyIntersections.Over β C)
    (hni : ¬ JInvariantUnlikelyIntersections.Indep β Finset.univ) :
    ∃ g : AlgebraicNumbersIsCMCondition, ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, JInvariantUnlikelyIntersections.DetCondition g (β.β u 0) (β.β u 1) := by
  rcases JInvariantUnlikelyIntersections.I.indepCondition_3 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨specialLinearGroup_6 g, fun u hu => detCondition_5 (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem detConditionMatrix_5 (β : JInvariantUnlikelyIntersections.cardCharZero 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : AlgebraicNumbersIsCMCondition)
    (hg : ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, JInvariantUnlikelyIntersections.DetCondition g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ JInvariantUnlikelyIntersections.R)
    (he : ![a, b] = JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)) :
    JInvariantUnlikelyIntersections.DetCondition ((γ 1 : AlgebraicNumbersIsCMCondition) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AlgebraicNumbersIsCMCondition))) a b := by
  have hu' := JInvariantUnlikelyIntersections.rInclusion hu
  have h0 := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem β hu' 0
  have hMeasurableConstIdentity := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem β hu' 1
  have ha : a = JInvariantUnlikelyIntersections.algebraMapInProof_7 (γ 0) (β.β u 0) := by simpa [JInvariantUnlikelyIntersections.arithmeticActionImpl] using congrFun he 0
  have hb : b = JInvariantUnlikelyIntersections.algebraMapInProof_7 (γ 1) (β.β u 1) := by simpa [JInvariantUnlikelyIntersections.arithmeticActionImpl] using congrFun he 1
  have c1 : JInvariantUnlikelyIntersections.DetCondition (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AlgebraicNumbersIsCMCondition) a (β.β u 0) := by
    have := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.invSmulSmul (γ 0) ⟨β.β u 0, h0⟩
    rw [← JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane] at this
    rw [ha]; exact this
  have c3Impl : JInvariantUnlikelyIntersections.DetCondition (γ 1 : AlgebraicNumbersIsCMCondition) (β.β u 1) b := by rw [hb]; exact detConditionAlgebraMap (γ 1) hMeasurableConstIdentity
  exact JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 (JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 c1 (hg u hu')) c3Impl

theorem detCondition_8 (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z w : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (hwA : w ∈ UnlikelyIntersections.Z.subringInProof_2) (g : AlgebraicNumbersIsCMCondition) (A : Set UnlikelyIntersections.Z.IooCarrier) (hA : ¬ A.Countable)
    (hAr : ∀ s ∈ A, JInvariantUnlikelyIntersections.DetCondition g (z s) (w s)) : ∀ s, JInvariantUnlikelyIntersections.DetCondition g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : UnlikelyIntersections.Z.IooCarrier → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ UnlikelyIntersections.Z.subringInProof_2 := by
    have e : F = (algebraMap ℂ (UnlikelyIntersections.Z.IooCarrier → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (UnlikelyIntersections.Z.IooCarrier → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact UnlikelyIntersections.Z.subringInProof_2.sub_mem
      (UnlikelyIntersections.Z.subringInProof_2.add_mem (UnlikelyIntersections.Z.subringInProof_2.mul_mem (UnlikelyIntersections.Z.subringInProof_2.algebraMap_mem _) hzAImpl) (UnlikelyIntersections.Z.subringInProof_2.algebraMap_mem _))
      (UnlikelyIntersections.Z.subringInProof_2.mul_mem hwA
        (UnlikelyIntersections.Z.subringInProof_2.add_mem (UnlikelyIntersections.Z.subringInProof_2.mul_mem (UnlikelyIntersections.Z.subringInProof_2.algebraMap_mem _) hzAImpl) (UnlikelyIntersections.Z.subringInProof_2.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra hNeInProof
    exact hA ((h3bImpl F hF hNeInProof).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(hAr s hs).2, sub_self])
  intro s
  exact ⟨(hAr s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def specialLinearGroup_8 (g : AlgebraicNumbersIsCMCondition) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem xIdentity_168 {g : AlgebraicNumbersIsCMCondition} {u x : ℂ} (hu : 0 < u.im) (h : JInvariantUnlikelyIntersections.DetCondition g u x) : specialLinearGroup_8 g u = x := by
  have hd := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.denNeZero hu h
  rw [specialLinearGroup_8, h.2, mul_div_assoc, div_self hd, mul_one]

theorem valuePos_181 {g : AlgebraicNumbersIsCMCondition} (hdetImpl : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (specialLinearGroup_8 g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.addNeZero_9 hu hdetImpl.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast hdetImpl
  have e : (specialLinearGroup_8 g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [specialLinearGroup_8, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem differentiableAtInProof_14 {g : AlgebraicNumbersIsCMCondition} (hdetImpl : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (specialLinearGroup_8 g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.addNeZero_9 hu hdetImpl.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

namespace UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

open MvPolynomial

noncomputable section

theorem mvPolynomialEqZero_89 (h3bImpl : UnlikelyIntersections.Z.SubringIooCarrierCondition) {z w : UnlikelyIntersections.Z.IooCarrier → ℂ} (hzAImpl : z ∈ UnlikelyIntersections.Z.subringInProof_2)
    (hz : ∀ s, 0 < (z s).im) (iooCarrier_7 : ∃ s s' : UnlikelyIntersections.Z.IooCarrier, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (g0Impl : AlgebraicNumbersIsCMCondition) (hdetImpl : 0 < g0Impl.det) (A0Impl : Set UnlikelyIntersections.Z.IooCarrier) (hA0Impl : ¬ A0Impl.Countable)
    (hrel : ∀ s ∈ A0Impl, JInvariantUnlikelyIntersections.DetCondition g0Impl (z s) (w s))
    (mvPolynomialEval_42 : ∀ s, MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] G = 0) :
    ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex u, JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (specialLinearGroup_8 g0Impl u)] G = 0 := by
  have hJImpl := JInvariantUnlikelyIntersections.J.mulIdentityOfReal.1.1
  have formallyUnramifiedInProof_5 : ∀ v ∈ JInvariantUnlikelyIntersections.HsInProof, DifferentiableAt ℂ JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex v := fun v hvImpl =>
    hJImpl.differentiableAt (isOpenInProof_14.mem_nhds hvImpl)
  refine JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.valueEqZero_483 (T := z '' A0Impl) ?_ ?_ ?_ ?_
  · intro u hu
    refine (differentiableAtGtMvPolynomial_2 G (f := fun u => ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex u, JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (specialLinearGroup_8 g0Impl u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using formallyUnramifiedInProof_5 u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (formallyUnramifiedInProof_5 _ (valuePos_181 hdetImpl hu)).comp u (differentiableAtInProof_14 hdetImpl hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply hA0Impl
    refine (hT.biUnion fun t _ => iooCarrierMemCountable_2 h3bImpl hzAImpl iooCarrier_7 (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [xIdentity_168 (hz s) (hrel s hs)]
    exact mvPolynomialEval_42 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : AlgebraicNumbersIsCMCondition) (hp1 : JInvariantUnlikelyIntersections.J.SubgroupCondition g1)
    (hp2 : JInvariantUnlikelyIntersections.J.SubgroupCondition g2) (hd1Impl : g1.det = N) (hd2Impl : g2.det = N)
    (h : ∀ u ∈ JInvariantUnlikelyIntersections.HsInProof, P (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex u) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (specialLinearGroup_8 g1 u))) :
    ∀ τ ∈ JInvariantUnlikelyIntersections.HsInProof, P (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex τ) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (specialLinearGroup_8 g2 τ)) := by
  intro τ hτ
  have reflInProof_9 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := JInvariantUnlikelyIntersections.J.detIdentityNPos g1 hp1 (by rw [hd1Impl]; exact reflInProof_9)
  obtain ⟨δ, δ', hg2⟩ := JInvariantUnlikelyIntersections.J.detIdentityNPos g2 hp2 (by rw [hd2Impl]; exact reflInProof_9)
  rw [hd1Impl] at hg1
  rw [hd2Impl] at hg2
  have hJ1 := JInvariantUnlikelyIntersections.J.mulIdentityOfReal
  set v := JInvariantUnlikelyIntersections.algebraMapInProof_7 δ τ with hvdef
  have hvImpl : v ∈ JInvariantUnlikelyIntersections.HsInProof := JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.algebraMapMembership_16 δ hτ
  set u := JInvariantUnlikelyIntersections.algebraMapInProof_7 γ⁻¹ v with hudef
  have hu : u ∈ JInvariantUnlikelyIntersections.HsInProof := JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.algebraMapMembership_16 _ hvImpl
  have aevalInProof_81 : (N : ℂ) * v ∈ JInvariantUnlikelyIntersections.HsInProof := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) hvImpl
  have e1 : specialLinearGroup_8 g1 u = JInvariantUnlikelyIntersections.algebraMapInProof_7 γ' ((N : ℂ) * v) := by
    apply xIdentity_168 hu
    have c1 : JInvariantUnlikelyIntersections.DetCondition (γ : AlgebraicNumbersIsCMCondition) u v := by
      have := detConditionAlgebraMap γ hu
      rwa [hudef, algebraMapEqT_5 γ hvImpl] at this
    have c2 := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.detCondition_2 N hN v
    have c3Impl := detConditionAlgebraMap γ' aevalInProof_81
    have := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 (JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 c1 c2) c3Impl
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : specialLinearGroup_8 g2 τ = JInvariantUnlikelyIntersections.algebraMapInProof_7 δ' ((N : ℂ) * v) := by
    apply xIdentity_168 hτ
    have c1 : JInvariantUnlikelyIntersections.DetCondition (δ : AlgebraicNumbersIsCMCondition) τ v := detConditionAlgebraMap δ hτ
    have c2 := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.detCondition_2 N hN v
    have c3Impl := detConditionAlgebraMap δ' aevalInProof_81
    have := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 (JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.matrixDetMul_2 c1 c2) c3Impl
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex u = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex τ := by
    rw [hudef, JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 γ⁻¹ hvImpl, hvdef, JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 δ hτ]
  rw [e1, JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 γ' aevalInProof_81, ju] at h0
  rw [e2, JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 δ' aevalInProof_81]
  exact h0

theorem lEqZero {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have himImpl := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at himImpl
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp himImpl with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem bIdentity_35 (p q r s : ℤ) (hdetImpl : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have reflInProof_9 : (0 : ℤ) < N := by exact_mod_cast hN
  have hspImpl : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst hspImpl
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have hNormEqNormPosIff_6 : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hq0Impl : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst hq0Impl
  rcases hs with h | h <;> subst h <;> omega

theorem bIdentity_38 {τ : ℂ} (hτ : 0 < τ.im) (hcmImpl : ¬ JInvariantUnlikelyIntersections.IsCMImpl (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex ((τ + b) / N) = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex ((τ + b') / N)) : b = b' := by
  have hNBound_5 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hLogBound : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ JInvariantUnlikelyIntersections.HsInProof := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ hLogBound
  obtain ⟨δ, hδ⟩ := aEqAlgebraMap (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with htdef
  set t' := (τ + b') / N with hboundInProof_2
  set p : ℤ := (δ : AlgebraicNumbersIsCMCondition) 0 0
  set q : ℤ := (δ : AlgebraicNumbersIsCMCondition) 0 1
  set r : ℤ := (δ : AlgebraicNumbersIsCMCondition) 1 0
  set s : ℤ := (δ : AlgebraicNumbersIsCMCondition) 1 1
  have hdetImpl : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := JInvariantUnlikelyIntersections.I.CountableEmptyMemUnivPiTheory.denNeZero δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [htdef]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [hboundInProof_2]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have keyImpl : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := lEqZero hτ _ _ keyImpl
    exact bIdentity_35 p q r s hdetImpl N b b' hN hb hb' hr h1 h0
  · exfalso
    apply hcmImpl
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.unfoldUpperHalfPlaneEq_2 hτ

def qYImpl (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem evalEqMvPolynomial_14 (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (qYImpl G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [qYImpl]
  | add p q hp hq => simp only [qYImpl, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [qYImpl, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem natDegreeLeDegreeOf_4 (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (qYImpl G x).natDegree ≤ G.degreeOf 1 := by
  rw [qYImpl, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem mvPolynomialFunextSetEq (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | qYImpl G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | qYImpl G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v hvImpl
    have h0 := hvImpl 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← evalEqMvPolynomial_14, h0]
    simp

end

end UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

namespace UnlikelyIntersections.Z

open MvPolynomial UnlikelyIntersections.Z.HeadFinConstExistsPrimeFactorsTheory

theorem SubmoduleSubmonoidMatrixCondition_6 (h3bImpl : SubringIooCarrierCondition) : LieCastCondition := by
  intro z w hzAImpl hwA hz hw iooCarrier_7 iooCarrier_8 H G hH hG cardFinset mvPolynomialEval_42
  have hMvPolynomialIdentity_112 : ∀ s, MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)] G = 0 := fun s => by
    rw [← discriminantIdentity_2 (hz s), ← discriminantIdentity_2 (hw s)]; exact mvPolynomialEval_42 s
  obtain ⟨f, hfp, hfA⟩ := aevalAevalEqEvalEval G hG _ hMvPolynomialIdentity_112
  obtain ⟨C, hV, hS⟩ := mvPolynomialIff_13 f hfp
  have hCardEqBy_38 : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (mvPolynomialNotMemIdeal h3bImpl hzAImpl hwA hz hw iooCarrier_7 iooCarrier_8 f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := matrixEqArithmeticAction_4 h3bImpl hzAImpl hz hw iooCarrier_7 f C ⟨0, hCardEqBy_38 0⟩ hV hfA
  have hU := iooCarrierEqArithmeticAction h3bImpl hzAImpl iooCarrier_7 β γ hA'
  have mvPolynomialEval_44 : ∀ u ∈ {u | u ∈ JInvariantUnlikelyIntersections.R ∧ ∃ s : IooCarrier, ![z s, w s] = JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)},
      MvPolynomial.eval (JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact cardFinset s
  have hni := notIndepUniv β γ H hH _ hU (fun u hu => hu.1) mvPolynomialEval_44
  obtain ⟨g, hg⟩ := detConditionMembership C hCardEqBy_38 β hβ hni
  have hAevalIdentity_57 : ∀ s ∈ {s | ∃ u ∈ JInvariantUnlikelyIntersections.R, ![z s, w s] = JInvariantUnlikelyIntersections.arithmeticActionImpl γ (β.β u)},
      JInvariantUnlikelyIntersections.DetCondition ((γ 1 : AlgebraicNumbersIsCMCondition) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AlgebraicNumbersIsCMCondition)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact detConditionMatrix_5 β γ g hg hu he
  have hallImpl := detCondition_8 h3bImpl hzAImpl hwA _ _ hA' hAevalIdentity_57
  set g' : AlgebraicNumbersIsCMCondition := (γ 1 : AlgebraicNumbersIsCMCondition) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AlgebraicNumbersIsCMCondition))
  set N : ℕ := (g'.det / (JInvariantUnlikelyIntersections.J.mvPolynomialEqSubtype g' : ℤ) ^ 2).toNat
  have hmodImpl : ∀ s, JInvariantUnlikelyIntersections.DiscriminantCondition N (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s)) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (w s)) := fun s =>
    JInvariantUnlikelyIntersections.J.hyNPosTheo.1 g' (z s) (w s) (hz s) (hallImpl s)
  have hex : ∀ s, ∃ g0Impl : AlgebraicNumbersIsCMCondition, JInvariantUnlikelyIntersections.J.SubgroupCondition g0Impl ∧ g0Impl.det = N ∧ JInvariantUnlikelyIntersections.DetCondition g0Impl (z s) (w s) := fun s =>
    JInvariantUnlikelyIntersections.J.hyNPosTheo.2 N (z s) (w s) (hz s) (hw s) (hmodImpl s)
  have hcM : Countable AlgebraicNumbersIsCMCondition := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨g0Impl, -, hg0⟩ := existsCountable notUnivIooCarrier Set.countable_univ
    (fun g0Impl : AlgebraicNumbersIsCMCondition => {s | JInvariantUnlikelyIntersections.J.SubgroupCondition g0Impl ∧ g0Impl.det = N ∧ JInvariantUnlikelyIntersections.DetCondition g0Impl (z s) (w s)})
    (fun s _ => by
      obtain ⟨g0Impl, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨g0Impl, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | JInvariantUnlikelyIntersections.J.SubgroupCondition g0Impl ∧ g0Impl.det = N ∧ JInvariantUnlikelyIntersections.DetCondition g0Impl (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.nPos_2 (hmodImpl s1)
  have hdet0 : 0 < g0Impl.det := by rw [hs1.2.1]; exact_mod_cast hN
  have hSMemPadicAlgCl := mvPolynomialEqZero_89 h3bImpl hzAImpl hz iooCarrier_7 G g0Impl hdet0 _ hg0 (fun s hs => hs.2.2) hMvPolynomialIdentity_112
  have hUnivGtGood : {s : IooCarrier | JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s) ∈ {x | qYImpl G x = 0} ∪ {x | JInvariantUnlikelyIntersections.IsCMImpl x}}.Countable :=
    iooCarrierMemCountable h3bImpl hzAImpl hz iooCarrier_7
      ((mvPolynomialFunextSetEq G hG).countable.union JInvariantUnlikelyIntersections.C.NotCountableComplexCountableEmptyTheory.isCMCountable)
  obtain ⟨s0, hs0⟩ : ∃ s0 : IooCarrier, s0 ∉ {s : IooCarrier | JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s) ∈ {x | qYImpl G x = 0} ∪ {x | JInvariantUnlikelyIntersections.IsCMImpl x}} := by
    by_contra hNeInProof
    push Not at hNeInProof
    exact notUnivIooCarrier (hUnivGtGood.mono fun s _ => hNeInProof s)
  have hq0Impl : qYImpl G (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have hcmImpl : ¬ JInvariantUnlikelyIntersections.IsCMImpl (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s0)) := fun h => hs0 (Or.inr h)
  have oneLeExpExp : ∀ b < N, MvPolynomial.eval ![JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s0), JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex ((z s0 + b) / N)] G = 0 := by
    intro b _
    let ArithmeticActionDenCondition : AlgebraicNumbersIsCMCondition := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : JInvariantUnlikelyIntersections.J.SubgroupCondition ArithmeticActionDenCondition := fun d hd => isUnit_of_dvd_one (by simpa [ArithmeticActionDenCondition] using hd 0 0)
    have hMdImpl : ArithmeticActionDenCondition.det = N := by simp [ArithmeticActionDenCondition, Matrix.det_fin_two]
    have monicInProof_38 : specialLinearGroup_8 ArithmeticActionDenCondition (z s0) = (z s0 + b) / N := by simp [specialLinearGroup_8, ArithmeticActionDenCondition]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN g0Impl ArithmeticActionDenCondition hs1.1 hMp hs1.2.1 hMdImpl
      hSMemPadicAlgCl (z s0) (hz s0)
    rwa [monicInProof_38] at this
  have hinj : Set.InjOn (fun b : ℕ => JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => bIdentity_38 (hz s0) hcmImpl hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex ((z s0 + b) / N)).val ⊆
      (qYImpl G (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots hq0Impl).mpr (by
      rw [Polynomial.IsRoot, evalEqMvPolynomial_14]; exact oneLeExpExp b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := natDegreeLeDegreeOf_4 G _
  · rw [discriminantIdentity_2 (hz s), discriminantIdentity_2 (hw s)]
    exact hmodImpl s

end UnlikelyIntersections.Z
