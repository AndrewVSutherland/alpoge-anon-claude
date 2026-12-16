module

public import P.VojtaSharpForm.JacobianHeightDescent.OpenImmersionRestriction2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.SndOneProdIteEqTheory
open Finset

theorem yNeZero_3 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : ValuationSubringNeZeroUnitGermData O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem mvPolynomialEqPolynomial_25 {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with hPdef
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [hPdef, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem mulEqAdd_10 {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem prodIdentity_72 {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : ValuationSubringNeZeroUnitGermData O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def huHcard (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def polynomialMvPolynomial_2 (y : Ω) : Ω := D y / y - 𝒲.ch y

def ArithmeticCondition_13 (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def basisFinrank (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * huHcard ρ (polynomialMvPolynomial_2 𝒲 D y))

omit [CharZero Ω] in
theorem huHcardIdentity_8 {y : Ω} (h : y ∈ O) : huHcard ρ y = ρ ⟨y, h⟩ := by simp [huHcard, h]

omit [CharZero Ω] in
theorem huHcardIdentity_5 {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    huHcard ρ (y + y') = huHcard ρ y + huHcard ρ y' := by
  rw [huHcardIdentity_8 ρ hy, huHcardIdentity_8 ρ hy', huHcardIdentity_8 ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem huHcardIdentity_7 {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    huHcard ρ (∑ i ∈ s, f i) = ∑ i ∈ s, huHcard ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, huHcardIdentity_8 ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, huHcardIdentity_5 ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem huHcardIffValuation (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : huHcard ρ y = 0 ↔ O.valuation y < 1 := by
  rw [huHcardIdentity_8 ρ h, hρ]

theorem oMembership_13 {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : polynomialMvPolynomial_2 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem inrUnit : ArithmeticCondition_13 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem inlZeroMul {y y' : Ω} (hy : ArithmeticCondition_13 𝒲 D y)
    (hy' : ArithmeticCondition_13 𝒲 D y') : ArithmeticCondition_13 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨fractionInProof, hyO⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨hHy_12, hByIdentity_24⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y fractionInProof y' hHy_12).1, ?_⟩
  rw [mulEqAdd_10 D (yNeZero_3 𝒲 fractionInProof) (yNeZero_3 𝒲 hHy_12)]
  exact add_mem hyO hByIdentity_24

@[simp] theorem basisFinrankIdentity_3 (y : Ω) : (basisFinrank ρ χ 𝒲 D y).fst = χ y := by simp [basisFinrank]

@[simp] theorem basisFinrankEqHuHcard (y : Ω) :
    (basisFinrank ρ χ 𝒲 D y).snd = χ y * huHcard ρ (polynomialMvPolynomial_2 𝒲 D y) := by simp [basisFinrank]

theorem basisFinrankEqZero : basisFinrank ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem basisFinrankEqOne_2 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    basisFinrank ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : polynomialMvPolynomial_2 𝒲 D 1 = -𝒲.ch 1 := by simp [polynomialMvPolynomial_2]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [basisFinrankEqHuHcard, hm, (huHcardIffValuation ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem basisFinrankIdentity_6 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : ArithmeticCondition_13 𝒲 D y) (hy' : ArithmeticCondition_13 𝒲 D y') :
    basisFinrank ρ χ 𝒲 D (y * y') = basisFinrank ρ χ 𝒲 D y * basisFinrank ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨fractionInProof, hyO⟩
  · rw [zero_mul, basisFinrankEqZero, zero_mul]
  rcases hy' with rfl | ⟨hHy_12, hByIdentity_24⟩
  · rw [mul_zero, basisFinrankEqZero, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y fractionInProof y' hHy_12
  have hl := mulEqAdd_10 D (yNeZero_3 𝒲 fractionInProof) (yNeZero_3 𝒲 hHy_12)
  have hAlgebraMapEqAlgebraMapMem : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : polynomialMvPolynomial_2 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      polynomialMvPolynomial_2 𝒲 D y + polynomialMvPolynomial_2 𝒲 D y' := by
    simp only [polynomialMvPolynomial_2, hl]; ring
  have h1 : polynomialMvPolynomial_2 𝒲 D (y * y') ∈ O := oMembership_13 𝒲 D hH (by rw [hl]; exact add_mem hyO hByIdentity_24)
  have hres := congrArg (huHcard ρ) hd
  rw [huHcardIdentity_5 ρ h1 hAlgebraMapEqAlgebraMapMem, (huHcardIffValuation ρ hρ hAlgebraMapEqAlgebraMapMem).2 hκ, add_zero,
    huHcardIdentity_5 ρ (oMembership_13 𝒲 D fractionInProof hyO) (oMembership_13 𝒲 D hHy_12 hByIdentity_24)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, basisFinrankEqHuHcard, basisFinrankEqHuHcard, basisFinrankEqHuHcard, basisFinrankIdentity_3, basisFinrankIdentity_3, hres,
    map_mul]
  ring

theorem basisFinrankIdentity_7 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ArithmeticCondition_13 𝒲 D (f i)) :
    ArithmeticCondition_13 𝒲 D (∏ i ∈ s, f i) ∧
      basisFinrank ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, basisFinrank ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨inrUnit 𝒲 D, by rw [prod_empty, prod_empty, basisFinrankEqOne_2 ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, basisFinrankIdentity_6 ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨inlZeroMul 𝒲 D ha' h1, rfl⟩

theorem basisFinrankIdentity_5 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : ArithmeticCondition_13 𝒲 D y) (k : ℕ) :
    ArithmeticCondition_13 𝒲 D (y ^ k) ∧ basisFinrank ρ χ 𝒲 D (y ^ k) = basisFinrank ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact inrUnit 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, basisFinrankEqOne_2 ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, basisFinrankIdentity_6 ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨inlZeroMul 𝒲 D ih.1 hy, rfl⟩

theorem basisFinrankIdentity_4 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, ArithmeticCondition_13 𝒲 D (q m)) (e : Fin n → ℕ) :
    ArithmeticCondition_13 𝒲 D (∏ m, q m ^ e m) ∧
      basisFinrank ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, basisFinrank ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := basisFinrankIdentity_7 ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (basisFinrankIdentity_5 ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (basisFinrankIdentity_5 ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem basisFinrankEqZero_2 [Nontrivial R] [IsAlgClosed Ω] (trivSqZeroExt_11 : CharZeroIsAlgClosedCondition_52)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, ArithmeticCondition_13 𝒲 D (F l))
    (hP : ∀ j, 𝒲.CondSuccCondition D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (basisFinrank ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [basisFinrankEqHuHcard]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := trivSqZeroExt_11 Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← mvPolynomialEqPolynomial_25] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have hTeqImpl : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have hTne : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl hAlgebraMapNeZero
    rw [hTeqImpl, mem_filter, hAlgebraMapNeZero, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have hMvPolynomialEval_3 : ∀ l ∈ T, polynomialMvPolynomial_2 𝒲 D (F l) ∈ O := fun l hl =>
    oMembership_13 𝒲 D ((hF l).resolve_left (hTne l hl)).1 ((hF l).resolve_left (hTne l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * huHcard ρ (polynomialMvPolynomial_2 𝒲 D (F l)) = χ (F l₀) * huHcard ρ (polynomialMvPolynomial_2 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← hTeqImpl, ← huHcardIdentity_7 ρ T _ hMvPolynomialEval_3,
    (huHcardIffValuation ρ hρ (sum_mem hMvPolynomialEval_3)).2 hcan, mul_zero]

end Dual

def arithmeticInProof_123 {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem prodEqElim {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ arithmeticInProof_123 M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [arithmeticInProof_123, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem elimEqZero_5 {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ arithmeticInProof_123 M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ arithmeticInProof_123 M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prodEqElim, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end Arithmetic.V.SharpForm.SndOneProdIteEqTheory
