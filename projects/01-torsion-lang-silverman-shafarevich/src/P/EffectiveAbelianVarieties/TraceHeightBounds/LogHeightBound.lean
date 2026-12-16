import P.EffectiveAbelianVarieties.TraceHeightBounds.LogHeightBound2
import P.EffectiveAbelianVarieties.TraceHeightBounds.LogHeightLeFinrank
import P.EffectiveAbelianVarieties.TraceHeightBounds.AEqAdd
import P.EffectiveAbelianVarieties.TraceHeightBounds.ValuationLeMul

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ] {δ ω : κ → L} {i : L →+* ℂ}
  {X : SubgroupRingAutMatrixActionData g k ⊤} (D : X.FormKerGtLatticeFormData N i) {a a' : V (Fin g)} {p y : toLexInProof (Fin g) N → L}

private theorem cardGtProd_2 {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (ZmultiplesCarrier (Fin g))} {q : ℕ}
    {F : α → V (Fin g) → ℂ} (h : ∀ s, ActionCondition Ω Λ q (F s)) (t : Finset α) :
    ActionCondition Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩, fun l _ => funext fun a => by simp [algebraicIndependentEqZero, ex]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul, add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def castSuccEqLast {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem inrEqProd {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → β) (b : β) :
    ∏ s, F s (castSuccEqLast J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, castSuccEqLast, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [castSuccEqLast, dite_eq_right s.2])

namespace SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData

theorem latticeGtForm (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → toLexInProof (Fin g) N) :
    ActionCondition X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact cardGtProd_2 (fun s => D.kerGt (u * s) (J s)) _

omit [Fintype κ] in
theorem latticeFinrank (δ : κ → L) (v) : ActionCondition X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (submoduleInProof_79 X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (submoduleInProof_79 _ _ _).smul_mem (i (u (δ v.1))) (D.latticeGtForm u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem algebraMapTrace_2 (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, IdealSpanCondition i (s ∘ p) fun b => D.form s b a) :
    IdealSpanCondition (algebraMap ℚ ℂ) (traceInProof δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (traceInProof δ p v) = i (algebraMap ℚ L (traceInProof δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, traceInProof, trace_eq_sum_automorphisms, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def matrixInProof_480 (a : V (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → toLexInProof (Fin g) N) (Option (Fin g)) ℂ :=
  matrixInProof_216 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem traceEqMatrix (δ : κ → L) (a : V (Fin g)) : matrixInProof_216 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.matrixInProof_480 a u v.2 j := by
  ext v j
  exact matrixIdentity_239 (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → toLexInProof (Fin g) N)) x => ∏ s, D.form (u * s) (v.2 s) x)
    (fun u v => (D.latticeGtForm u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem eNeMatrix (N₀ : N ≠ 0) (a : V (Fin g)) : ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    matrixGt (D.matrixInProof_480 a 1) (fun t => castSuccEqLast J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * tangentImpl N X.Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := cNeMatrixGt X.pNeEval N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (matrixGtIdentity (fun b => (D.kerGt 1 b).1)
    (cardGtProd_2 (fun s => D.kerGt s.1 (J s)) Finset.univ).1 a) I
  rw [show D.form 1 = fun b x => valuationIdentity_4 N X.Ω ((N : ℝ) • x) b from funext₂ D.valueEqZero_91, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [matrixInProof_480, matrixInProof_216, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.valueEqZero_91,
    fun x => inrEqProd fun s b => D.form s b x]

theorem traceNeZero (h : IntegralIsIntegralDualFormData c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) :
    matrixGt (matrixInProof_216 (D.trace δ) a) ≠ 0 := by
  classical
  choose J hJImpl using ne
  obtain ⟨e, e₀, he⟩ := D.eNeMatrix N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (fieldIdentityDet N₀ hN X.Ω X.pNeEval ((N : ℝ) • a))
  rw [traceEqMatrix]
  refine h.sumNeZero_2 i (Function.ne_iff.2 ⟨fun t => castSuccEqLast (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => hJImpl s)) (mul_ne_zero e₀ hI)

omit [IsGalois ℚ L] in
private theorem traceEqForm (h : IntegralIsIntegralDualFormData c δ ω) (J a) :
    ∑ j, i (ω j) * D.trace δ (j, J) a = ∏ s, D.form s (J s) a := by
  classical
  have key (u : L ≃ₐ[ℚ] L) : ∑ j, i (ω j) * i (u (δ j)) = if u = 1 then 1 else 0 := by
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e => ?_⟩ rfl rfl)
    · exact i.injective (DFunLike.congr_fun e x).symm
    · rw [e]
      rfl
  simp only [trace, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, key]

omit [IsGalois ℚ L] in
theorem existsFormProdNeZeroIff (h : IntegralIsIntegralDualFormData c δ ω) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) {z : ℂ}
    (e : (D.trace δ · a) = z • (D.trace δ · a')) :
    ∃ z' : ℂ, valuationIdentity_4 N X.Ω ((N : ℝ) • a) = z' • valuationIdentity_4 N X.Ω ((N : ℝ) • a') := by
  classical
  choose J hJImpl using ne
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => hJImpl s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.traceEqForm h (castSuccEqLast (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.traceEqForm h, inrEqProd fun s b => D.form s b a, inrEqProd fun s b => D.form s b a', D.valueEqZero_91] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem logHeightBound_17 (h : IntegralIsIntegralDualFormData c δ ω) (N₀ : N ≠ 0) (hN : Even N) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c')
    (hy : IdealSpanCondition i y (intermediateFieldInProof_3 N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, IdealSpanCondition i (s ∘ p) fun b => D.form s b a) {π}
    (hπ : IdealSpanCondition (algebraMap ℚ ℂ) π (matrixGt (matrixInProof_216 (D.trace δ) a))) :
    logHeight y / finrank ℚ L - (c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * logHeight (traceInProof δ p) ≤ logHeight π := by
  classical
  rw [traceEqMatrix] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.logHeightLeFinrank_14 i (D.matrixInProof_480 a) hπ
  obtain ⟨e, e₀, he⟩ := D.eNeMatrix N₀ a
  have hx : IdealSpanCondition i p (valuationIdentity_4 N X.Ω ((N : ℝ) • a)) := by simpa only [D.valueEqZero_91] using! hp 1
  choose f f₀ hf using hp
  have t₀ := fieldIdentityDet N₀ hN X.Ω X.pNeEval ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [valuationIdentity_4] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → toLexInProof (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => castSuccEqLast J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) * (e * tangentImpl N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → toLexInProof (Fin g) N) : L := (Y fun t => castSuccEqLast (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : tangentImpl N X.Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => castSuccEqLast J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank ℚ L * logHeight p := by
    have k (s : L ≃ₐ[ℚ] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₀.ne').1 (ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → toLexInProof (Fin g) N) × (_ → toLexInProof (Fin g) N)) t => castSuccEqLast q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀, logHeight_pow] at h₅
  have h₆ := mvPolynomialInProof_4 L i X.Ω _ y p w X.pNeEval hy hx ⟨_, div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.logHeightBound_10 p) (show (0 : ℝ) ≤ finrank ℚ L * (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData

end ExplicitAbelianVarieties
