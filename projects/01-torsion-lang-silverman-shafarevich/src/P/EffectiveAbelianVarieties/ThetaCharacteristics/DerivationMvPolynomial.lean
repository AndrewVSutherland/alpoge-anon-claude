import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

def derivationMvPolynomial {n : Type} (k : ℤ) : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem hasSumInProof_6 {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem prodGt_54 {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine hasSumInProof_6 this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem sumGt_62 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (k : ℤ) (b : toLexInProof (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b)))) := by
  obtain ⟨c, c₀, hc⟩ := sumBound_11 h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (expGt.mul_left _) fun l => normLeExp_3 (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := mapsToIdentity Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine hasSumInProof_6 (s.hasSum.mul_left (ex (ofRealIdentity (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))).1 ⬝ᵥ mapsToIdentity Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← addEqMul_2, ← addEqMul_2]
  congr 1
  have e₁ : ofRealIdentity (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [ofRealIdentity, existsEncArr, natDegreeEqEval, derivationMvPolynomial, div_eq_inv_mul, mul_assoc]
  have e₂ : ofRealIdentity (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [ofRealIdentity, existsEncArr, natDegreeEqEval, derivationMvPolynomial, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [mapsToIdentity, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProductMulVecMulVecTransposeEq h.1 u w, two_smul]
  field_simp
  ring

theorem rowGt_4 {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (k : ℤ) (m : Fin l → toLexInProof (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval (m j))))) := by
  refine hasSumInProof_6 ((prodGt_54 fun j => sumGt_62 z h k (m j)).tsum_fiberwise (cardEqT m)) fun M => ?_
  have e : cardEqT m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | cardEqT m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, cardEqT m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => cardEqT m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← sumEqProd, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (valueNeZero_7 _), ih]
  · congr 2
    simp only [cardEqT, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem topGt_3 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    MvPolynomialTotalDegreeCondition_2 (ex (k / r ^ 2)) D ⊤ fun b : toLexInProof (Fin g) r => intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (rowGt_4 z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem subMembership_27 (z : r ≠ 0) {a : ZmultiplesCarrier (Fin g)} (h : r • a ∈ submoduleInProof_19 _) :
    ∃ b : toLexInProof (Fin g) r, a - natDegreeEqEval b ∈ submoduleInProof_19 _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := PadicAlgClRingAutTheory.isIntegralIff_2.1 h
  obtain ⟨b, hb⟩ := SpanBoundArithmeticActionCondition.polynomialIdentity (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have tendstoGtAtTop : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, PadicAlgClRingAutTheory.isIntegralIff_2.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', SpanBoundArithmeticActionCondition.up] at this
    simp only [natDegreeEqEval, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', SpanBoundArithmeticActionCondition.up] at this
    simp only [natDegreeEqEval, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem castNeZeroFieldSimpMem_2 (z : r ≠ 0) (b : toLexInProof (Fin g) r) : r • natDegreeEqEval b ∈ submoduleInProof_19 _ := by
  have tendstoGtAtTop : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine PadicAlgClRingAutTheory.isIntegralIff_2.2 ⟨SpanBoundArithmeticActionCondition.up b, ?_⟩
  ext i <;> simp [natDegreeEqEval, SpanBoundArithmeticActionCondition.up] <;> field_simp

theorem subMemSubmodule_8 {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : ZmultiplesCarrier (Fin g)} (ha : n • a ∈ submoduleInProof_19 _) :
    derivationMvPolynomial k a - a ∈ submoduleInProof_19 _ := by
  obtain ⟨l, e⟩ := PadicAlgClRingAutTheory.isIntegralIff_2.1 ha
  refine PadicAlgClRingAutTheory.isIntegralIff_2.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [derivationMvPolynomial]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [derivationMvPolynomial, h, ← this]
  ring

theorem addMemSubAddCancelMem (k : ℤ) {a : ZmultiplesCarrier (Fin g)} (ha : a ∈ submoduleInProof_19 _) : derivationMvPolynomial k a ∈ submoduleInProof_19 _ := by
  have := add_mem (subMemSubmodule_8 (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem mulIdentity_540 (k : ℤ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm (derivationMvPolynomial k a) (derivationMvPolynomial k b) = k * subIsSymm a b := by
  simp [subIsSymm, derivationMvPolynomial, mul_sub]

theorem mulEqS_2 {a b : ZmultiplesCarrier (Fin g)} {m n : ℕ} (ha : m • a ∈ submoduleInProof_19 _) (hb : n • b ∈ submoduleInProof_19 _) :
    ∃ s : ℤ, m * n * subIsSymm a b = s := by
  obtain ⟨s, -, e, -⟩ := PadicAlgClRingAutTheory.existsDotProduct ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [subIsSymm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem addNeZero_12 (s : subringMvPolynomial Ω) (a : ZmultiplesCarrier (Fin g)) : ∃ b, 2 • b ∈ submoduleInProof_19 _ ∧ intermediateFieldInProof Ω (existsEncArr (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.valueNeZero_10 even_two two_ne_zero ((2 : ℝ)⁻¹ • existsEncArr a))
  refine ⟨natDegreeEqEval b, castNeZeroFieldSimpMem_2 two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • existsEncArr a + mvPolynomialEqAeval b = existsEncArr (a + natDegreeEqEval b) := by
    ext i <;> simp [existsEncArr, mvPolynomialEqAeval, natDegreeEqEval]
  simp only [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, this, e, mul_zero, Pi.zero_apply]

theorem valueNeZero_279 (d : 2 ∣ r) (z : r ≠ 0) (s : subringMvPolynomial Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    polynomialInProof_3 fun b : toLexInProof (Fin g) r => intermediateFieldInProof Ω (existsEncArr (derivationMvPolynomial k (natDegreeEqEval b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, lamSubmodule⟩ := addNeZero_12 s (derivationMvPolynomial k (natDegreeEqEval b))
  obtain ⟨b', e⟩ := subMembership_27 z (a := natDegreeEqEval b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (castNeZeroFieldSimpMem_2 z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => lamSubmodule ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (intermediateFieldGt_2 s one_ne_zero).mapsToIdentity (derivationMvPolynomial k (natDegreeEqEval b')) _ (sub_mem (addMemSubAddCancelMem k e) (subMemSubmodule_8 h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end ThetaConstants.K.frameInProof

end
