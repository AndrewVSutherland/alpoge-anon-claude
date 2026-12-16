import P.ExplicitAbelianVarieties.ThetaHeightBounds.EncardLeCard
import P.ExplicitAbelianVarieties.ThetaHeightBounds.FinrankBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.AEqAdd
import P.ExplicitAbelianVarieties.ThetaHeightBounds.LogHeightBound
import P.ExplicitAbelianVarieties.ThetaConstants.ComputableFactorialCondition

section

open ExplicitBounds.NumberFieldFinrankCondition_18 ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ]
    {δ ω : κ → L} {i : L →+* ℂ}
  {X : SubgroupRingAutMatrixActionData g k ⊤} (D : X.FormKerGtLatticeFormData N i) {a a' : FinInProof (Fin g)}
    {p y : FactorialCarrier (Fin g) N → L}

private theorem cardGtProd_2 {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {Λ : AddSubgroup (ExplicitBoundsCarrier (Fin g))} {q : ℕ}
    {F : α → FinInProof (Fin g) → ℂ} (h : ∀ s, ActionCondition Ω Λ q (F s)) (t : Finset α) :
    ActionCondition Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by
      simp [expInProof_3]⟩, fun l _ => funext fun a => by simp [expDifferentiable, expInProof_3]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul,
      add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def castSuccEqLast {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem inrEqProd {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) :
    ∏ s, F s (castSuccEqLast J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, castSuccEqLast, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [castSuccEqLast, dite_eq_right s.2])

namespace SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData

theorem latticeGtForm (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → FactorialCarrier (Fin g) N) :
    ActionCondition X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact cardGtProd_2 (fun s => D.kerGt (u * s) (J s)) _

omit [Fintype κ] in
theorem latticeFinrank (δ : κ → L) (v) :
    ActionCondition X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (submoduleInProof_79 X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (submoduleInProof_79 _ _ _).smul_mem (i (u (δ v.1))) (D.latticeGtForm u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem algebraMapTrace_2 (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, IdealSpanCondition i (s ∘ p) fun b =>
    D.form s b a) :
    IdealSpanCondition (algebraMap ℚ ℂ) (traceInProof δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (traceInProof δ p v) = i (algebraMap ℚ L (traceInProof δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, traceInProof, trace_eq_sum_automorphisms, map_sum,
    smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def matrixInProof_480 (a : FinInProof (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → FactorialCarrier (Fin g) N) (Option (Fin g)) ℂ :=
  matrixInProof_216 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem traceEqMatrix (δ : κ → L) (a : FinInProof (Fin g)) : matrixInProof_216 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.matrixInProof_480 a u v.2 j := by
  ext v j
  exact matrixIdentity_239 (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → FactorialCarrier (Fin g) N)) x => ∏ s,
    D.form (u * s) (v.2 s) x)
    (fun u v => (D.latticeGtForm u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem eNeMatrix (N₀ : N ≠ 0) (a : FinInProof (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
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

theorem traceNeZero (h : IntegralIsIntegralDualFormData c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b,
    D.form s b a ≠ 0) :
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
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e =>
      ?_⟩ rfl rfl)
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
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => hJImpl s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1},
    D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.traceEqForm h (castSuccEqLast (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.traceEqForm h, inrEqProd fun s b => D.form s b a, inrEqProd fun s b => D.form s b a',
      D.valueEqZero_91] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem logHeightBound_17 (h : IntegralIsIntegralDualFormData c δ ω) (N₀ : N ≠ 0) (hN : Even N) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c')
    (hy : IdealSpanCondition i y (intermediateFieldInProof_3 N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, IdealSpanCondition i (s ∘ p) fun b =>
      D.form s b a) {π}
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
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → FactorialCarrier (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => castSuccEqLast J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) *
        (e * tangentImpl N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → FactorialCarrier (Fin g) N) : L :=
    (Y fun t => castSuccEqLast (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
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
      (div_left_inj' d₀.ne').1 (logHeightIdentity_5 (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → FactorialCarrier (Fin g) N) × (_ →
    FactorialCarrier (Fin g) N)) t => castSuccEqLast q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀,
    logHeight_pow] at h₅
  have h₆ := mvPolynomialInProof_4 L i X.Ω _ y p w X.pNeEval hy hx ⟨_,
    div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.logHeightBound_10 p) (show (0 : ℝ) ≤ finrank ℚ L *
    (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Height Module

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem SubgroupRingAutMatrixActionData.MvPolynomialTotalDegreeCondition_7.ringHomLeT (algebraicIndependentIdentity : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c)
    (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : SubgroupRingAutMatrixActionData g k ⊤} (sep : X.MvPolynomialTotalDegreeCondition_7 r) (r₀ : r ≠ 0) (hd : d = factorialInProof_15 g k N)
    (hn : n = denseInProof_7 g k N d) (hr : (boundInProof_3 e N d n).factorial ∣ r) :
      X.isLocalRingIdentity.encard ≤ ((2 * 3 ^ factorialInProof_58 g d n c
      (∑ m ∈ Finset.range (boundInProof e n (formInProof_2 n * d + 1)),
        C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.finrankBound_13 N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := existsFinrankFactorial L
  have hF : factorialInProof_26 (finrank ℚ L) ≤ factorialInProof_26 d := by
    unfold factorialInProof_26
    gcongr
  choose a ha using fun m : X.isLocalRingIdentity => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : IdealSpanCondition i (p b hb) (valuationIdentity_4 N X.Ω ((N : ℝ) • explicitBounds_6 b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.valueEqZero_91 · (explicitBounds_6 b))).symm.trans h.2⟩
  have ne (b : ExplicitBoundsCarrier (Fin g)) (hb : (b : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity) (s) :
    ∃ l, D.form s l (explicitBounds_6 b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', infinitePlaceInProof, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (valuationIdentityNeZero X.pNeEval even N₀ ((N : ℝ) • explicitBounds_6 b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinitePlaceInProof fun z => hl (by
      simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : ExplicitBoundsCarrier (Fin g)) : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity :=
    fun σ => map_zero _
  have hy : IdealSpanCondition i (p 0 zero) (intermediateFieldInProof_3 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [valuationIdentityIdentity_8 X.pNeEval, show explicitBounds_6 (0 : ExplicitBoundsCarrier (Fin g)) = 0 by
      ext <;> simp [explicitBounds_6]]
    simp [expDifferentiable, intermediateFieldInProof_3, explicitBounds, expEqOne]
  choose J hJImpl using ne 0 zero
  have hE := D.latticeGtForm 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 :=
    fun z => Finset.prod_ne_zero_iff.2 (fun s _ => hJImpl s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.latticeFinrank δ
  have mem (m : X.isLocalRingIdentity) : (a m : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) →
    FactorialCarrier (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, cardEqPts,
      Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, denseInProof_7, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) :
    logHeight (traceInProof δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * factorialInProof_26 d : ℕ) := by
    have h₁ := frame.logHeightBound_10 (p b hb)
    have h₂ := logHeightBound_11 X.pNeEval N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := mNeSubmodule b
      obtain ⟨l, hl⟩ := submoduleIff_10.1 hm
      exact_mod_cast smulComm (a := explicitBounds_6 b) ⟨m, l, m₀, .trans (by
        ext <;> simp [explicitBounds_6]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg)
      (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := mulLeRange_3 algebraicIndependentIdentity (n := n) (r := formInProof_2 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b,
    D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => matrixInProof_216 (D.trace δ) x) (SubgroupRingAutMatrixActionData.ofFiniteSecGt theta hE E₀ hS)
    (fun j Q hQ z x => evalEqZero_39 (fun l => (theta l).1) hQ
      (SubgroupRingAutMatrixActionData.mvPolynomialEqZero_8 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.traceNeZero frame N₀ even x.2)
    (fun f => (SubgroupRingAutMatrixActionData.qNeIsHomogeneous_2 theta (by positivity) f).imp fun _ q =>
      ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, denseInProof_7]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold denseInProof
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : ExplicitBoundsCarrier (Fin g) // (b : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity} =>
      ⟨explicitBounds_6 b, ne b b.2⟩)
    (fun b => D.algebraMapTrace_2 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.evalEqZero_9 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * factorialInProof_26 d) : ℕ)) (by
      positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.logHeightBound_17 frame N₀ even mvPolynomialInProof_4 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (encardLeCard_3 (X.latticeLePow (mul_ne_zero X.ne_zero N₀))
    (x := fun m => traceInProof δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz =>
      ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.algebraMapTrace_2 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.traceNeZero frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [factorialInProof_58, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.algebraMapTrace_2 δ (hp _ (mem m))
    obtain ⟨κ', infinitePlaceInProof, hκ'⟩ := D.algebraMapTrace_2 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.existsFormProdNeZeroIff frame (ne _ (mem m)) (z := κ * z / κ') (a' :=
      explicitBounds_6 (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := aEqAdd_6 X.pNeEval N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (submoduleIff_10.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [explicitBounds_6, mul_sub]

theorem ptsLeEval (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k =>
    f (g, k)).sum).sum,
    fun hf => IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14 (by
      fun_prop) (IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14 (by
        fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (rangeBound_3 (fun k => f (g, k)) (by omega)).trans (rangeBound_3
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

end ExplicitAbelianVarieties

end
