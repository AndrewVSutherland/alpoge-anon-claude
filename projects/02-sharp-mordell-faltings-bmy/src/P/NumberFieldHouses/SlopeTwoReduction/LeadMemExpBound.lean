import P.NumberFieldHouses.SlopeTwoReduction.SubmoduleSubfield

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.HomFalseNeTrueTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm NumberFieldFinrankCondition_27
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : FrameTopSideSideData r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem symbolIdentity_3 (x y : MvPolynomial (IhCases r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem symbolIdentity_7 (x : MvPolynomial (IhCases r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem symbolIdentity_10 (x y : MvPolynomial (IhCases r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem symbolMemSubmoduleDep_4 : (symbol p 2 f.computableGt).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 := by
  have ha := symbolMemSubmoduleDep (p := p) 1 (Sum.inl 0 : IhCases r)
  have hb := symbolMemSubmoduleDep (p := p) 1 (Sum.inl 1 : IhCases r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ)).coeff 0 ∈
      submoduleDep p _ (PrimeFieldClosure p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (IhCases r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold FrameTopSideSideData.computableGt FrameTopSideSideData.snd
  generalize f.fieldIdentity = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem addLtCard : f.e * f.expBound 2 = f.k * f.expBound 0 + f.e * f.expBound 1 ∧ f.expBound 3 = 7 ∧ f.expBound 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ symbolInProof r := by
  have h : symbolInProof r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold symbolInProof; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show FrameTopSideSideData.e (.inl x) * (21 * FrameTopSideSideData.k (.inl x) + 20) =
        FrameTopSideSideData.k (.inl x) * (7 * FrameTopSideSideData.e (.inl x)) + FrameTopSideSideData.e (.inl x) * (14 * FrameTopSideSideData.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem inlEqExpBound (hs : PrimeDepCondition_10) (hp : p ≠ 2) (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) :
    ∃ (u : ℕ) (Z : ExpSymSubmoduleValuationSubringData p 2 (IhCases r)), f.inlInProof_13 2 = u + 1 ∧
      f.shiftExpBound = 2 * u + f.e * f.expBound 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.mvPolynomialIdentity).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 u fun _ => 0) ∧
      (symbol p 2 f.mvPolynomialIdentity).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (1 / p) ∧ (symbol p 2 f.mvPolynomialIdentity).coeff 1 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 ∧
      Z ∈ submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.mvPolynomialIdentity).coeff 0 ^ p) ^ 2 * addZeroUnfold (symbol p 2 f.computableGt) (symbol p 2 f.snd) =
        addZeroUnfold (symbol p 2 f.top) (symbol p 2 f.mvPolynomialIdentity * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.mvPolynomialIdentity = 1 := by
      rw [FrameTopSideSideData.mvPolynomialIdentity, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [FrameTopSideSideData.inlInProof_13, hf], by simp [FrameTopSideSideData.shiftExpBound, FrameTopSideSideData.inlInProof_13, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact xMemSubmoduleSubfield (submoduleSubfieldGtZero le_rfl (depMembership_8 _) (depMembership_8 _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact qMemDep_5 (by positivity) (depMembership_8 _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, FrameTopSideSideData.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := addLtCard f
    have hu : f.mvPolynomialIdentity = f.sizeZMod 3 := by rw [FrameTopSideSideData.mvPolynomialIdentity, hf, if_pos rfl]
    have ht : f.top = f.sizeZMod 3 * f.computableGt - f.sizeZMod 4 * f.snd := by rw [FrameTopSideSideData.top, hf, if_pos rfl]
    have hε := symbolGtZero (p := p) (w := expBound r) (g := f.natDegreeIdentity) (m := f.inlInProof_13) (o := o) (.inr (f, 3))
    have hA := symbolGtZero (p := p) (w := expBound r) (g := f.natDegreeIdentity) (m := f.inlInProof_13) (o := o) (.inr (f, 4))
    have hd := symbolMemSubmoduleDep (p := p) 1 (.inr (f, 3) : IhCases r)
    rw [show expBound r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show expBound r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.computableGt).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (1 : ℕ) fun v => o v 1 :=
      xMemSubmoduleSubfield_2 (symbolGt (g := f.natDegreeIdentity) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (1 : ℕ) fun v => o v 1 :=
      symbolGt (g := f.natDegreeIdentity) 1
    have z₁ := submoduleSubfieldGtAdd (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous hl') 2) (sub_mem (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous hA.1) hε.2) (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous hε.1) hA.2))
    have z₂ := submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous (mulGt_2 hε.1 hl'))
      (submoduleSubfieldBound_7 (aevalMemPow (hs p hp).1 (mulGt_2 hε.1 hl) (neg_mem (mulGt_2 hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [FrameTopSideSideData.inlInProof_13, hf], by simp [FrameTopSideSideData.shiftExpBound, FrameTopSideSideData.inlInProof_13, hf], hε.1, hd.1, hd.2,
      add_mem (xMemSubmoduleSubfield z₁ (by norm_num) (by norm_num) fun v => ?_) (xMemSubmoduleSubfield z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).mvPolynomialInProof_4.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).mvPolynomialInProof_4.2.2.2 hf]
    · simp only [FrameTopSideSideData.sizeZMod, symbolIdentity_10, symbolIdentity_3, addZeroUnfold, coeffIdentity_146 hs hp, powerSeriesIdentity_3 hs hp, coeffIdentity_46,
        coeffIdentity_99, sub_pow_char, mul_pow]
      ring

private theorem coeffGtAdd (hs : PrimeDepCondition_10) (hp : p ≠ 2) {n L Y E M : WittVector p (ExpSymSubmoduleValuationSubringData p 2 (IhCases r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 b fun v => o v 3)
    (hCoeffMemExpBound_2 : Y.coeff 1 ∈ submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 c fun v => o v 4)
    (hCoeffMemExpBound : E.coeff 1 ∈ submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (depInProof_6 p) ∈
      submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [powerSeriesIdentity_3 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), coeffIdentity_46, coeffIdentity_4, coeffIdentity_4,
    coeffIdentity_4]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine xMemSubmoduleSubfield (submoduleSubfieldGtAdd (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous hM) (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous hL) (e + 1)))
      (coeffGtMul hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).mvPolynomialInProof_4.2.2.1]]
  · refine xMemSubmoduleSubfield (submoduleSubfieldGtAdd (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous hM) (e + 2)) (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous (adjoinRootEqAlgebraMap hY k))
      (coeffGtMul hs hp hE hCoeffMemExpBound (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).mvPolynomialInProof_4.2.1, rel v]]
  · refine xMemSubmoduleSubfield (submoduleSubfieldGtAdd (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous hM) (e + 2)) (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous (adjoinRootEqAlgebraMap hE (e + 1)))
      (coeffGtMul hs hp hY hCoeffMemExpBound_2 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).mvPolynomialInProof_4.1, rel v]]
  · refine xMemSubmoduleSubfield (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous hM) (submoduleSubfieldBound_7 (aevalMemPow (hs p hp).1
      (xMemSubmoduleSubfield_2 (mulGt_2 (adjoinRootEqAlgebraMap hn (e + 1)) (adjoinRootEqAlgebraMap hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (mulGt_2 (mulGt_2 (adjoinRootEqAlgebraMap hY k) (adjoinRootEqAlgebraMap hE (e + 1))) (adjoinRootEqAlgebraMap hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).mvPolynomialInProof_4.1, (hg v).nonneg 3, rel v]]

private theorem aevalGt_18 (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) {B : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.computableGt).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 ∧
    ∀ x ∈ submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o (symbolInProof r - 1) (f.shiftExpBound + 2)
      fun v => f.leastShift (o v) + G v, aeval ![(symbol p 2 f.computableGt).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        submoduleSubfield_25 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o (symbolInProof r) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
          fun v => f.leastShift (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, hSymbol_58, -⟩ := symbolMemSubmoduleDep_4 (p := p) f
  have hl : (symbol p 2 f.computableGt).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (1 : ℕ) fun v => o v 1 :=
    xMemSubmoduleSubfield_2 (symbolGt (g := f.natDegreeIdentity) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (1 : ℕ) fun v => o v 1 :=
    symbolGt (g := f.natDegreeIdentity) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨qMemDep_5 (by linarith) (submoduleDepBound_5 _ _ δ (aevalMemPow hB dl hSymbol_58)), fun x hx => submoduleSubfieldBound_6 _
    (xMemSubmoduleSubfield (submoduleSubfieldGtAdd (submoduleSubfieldBound_9 δ (aevalMemPow hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem symbolIdentity_8 {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.hNeBoundedDegree = symbol p 2 (f.sizeZMod 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.sizeZMod 0) ^ f.k * symbol p 2 (f.sizeZMod 1) ^ (e + 1) * (symbol p 2 f.mvPolynomialIdentity * symbol p 2 f.snd) ^ (e + 1) ∧
    mvPolynomialSubfield p 2 f.lead = ((symbol p 2 f.mvPolynomialIdentity).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.sizeZMod 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [FrameTopSideSideData.hNeBoundedDegree, he]
    simp only [symbolIdentity_10, symbolIdentity_3, symbolIdentity_7]
    ring
  · rw [evalIdentity_112, FrameTopSideSideData.lead, he, Nat.add_sub_cancel]
    simp only [symbolIdentity_3, symbolIdentity_7, coeffIdentity_46, coeffIdentity_4]
    ring

private theorem sumEqRange {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem leadMemExpBound (hs : PrimeDepCondition_10) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)}
    (hh : EtaleCoordinatesCondition_8 B A) (hg : ∀ v, f.LeastShiftRelSymbolData (o v) (G v)) :
    mvPolynomialSubfield p 2 f.lead * natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈
    submoduleSubfield_25 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o (symbolInProof r) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
      (fun v => f.leastShift (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      submoduleInProof_57 p 2 (symbolInProof r) FrameTopSideSideData.hNeBoundedDegree := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨dBImpl, castAddNatAdd_2⟩ := aevalGt_18 f hg hB δ₁ δ₂
  obtain ⟨-, hAevalGt_6⟩ := aevalGt_18 f hg hA δ₁ δ₂
  obtain ⟨u, Z, hMinpolyIdentity_7, hSymbol_84, hU, hSymbol_72, hSymbol_63, hZImpl, hW⟩ := inlEqExpBound f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := addLtCard f
  obtain ⟨-, hSymbol_73, dl₁⟩ := symbolMemSubmoduleDep_4 (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := symbolIdentity_8 (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.computableGt).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (1 : ℕ) fun v => o v 0 :=
    symbolGt (g := f.natDegreeIdentity) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (1 : ℕ) fun v => o v 1 :=
    symbolGt (g := f.natDegreeIdentity) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (u + 1) fun v => o v 2 :=
    xMemSubmoduleSubfield_2 (symbolGt (g := f.natDegreeIdentity) 2) le_rfl (by rw [hMinpolyIdentity_7, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.sizeZMod 2)).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (f.expBound 2) fun v => o v 5 :=
    symbolGt (g := f.natDegreeIdentity) 5
  have hM : (symbol p 2 f.mvPolynomialIdentity * symbol p 2 f.snd).coeff 0 ∈
      submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 2 (u + 1) fun v => o v 1 := by
    rw [coeffIdentity_46]
    exact xMemSubmoduleSubfield_2 (mulGt_2 hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous (adjoinRootEqAlgebraMap hn (e + 1))) (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous hL) e)
  rw [← coeffIdentity_4 (symbol p 2 (f.sizeZMod 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step hSymbol_84 he
  have stepIdentity_8 : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ symbolInProof r := by exact_mod_cast step
  have hExpBoundIdentity_3 : (f.shiftExpBound : ℝ) = 2 * u + (e + 1) * f.expBound 2 + e * (u + 1) := by exact_mod_cast hSymbol_84
  have order : ∀ v, f.leastShift (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [FrameTopSideSideData.leastShift, hfe, Nat.cast_succ, add_sub_cancel_right]
  have pairwiseEqInjOn : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).mvPolynomialInProof_4.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).mvPolynomialInProof_4.2.2.2 hf]
  have t₀ := castAddNatAdd_2 _ (xMemSubmoduleSubfield (submoduleSubfieldGtAdd hN hZImpl) (by push_cast; linarith only [stepIdentity_8, e₁, k₁])
    (by push_cast; linarith only [hExpBoundIdentity_3]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.sizeZMod 0)).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (f.expBound 0) fun v => o v 3 :=
    symbolGt (g := f.natDegreeIdentity) 3
  have hE : (symbol p 2 (f.sizeZMod 1)).coeff 0 ∈ submoduleSubfield_43 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (f.expBound 1) fun v => o v 4 :=
    symbolGt (g := f.natDegreeIdentity) 4
  have second : ∀ i, (symbol p 2 (f.sizeZMod i)).coeff 1 ∈
      submoduleSubfield_42 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o 1 (f.expBound i) fun _ => 0 := fun i =>
    (symbolGtZero (p := p) (w := expBound r) (g := f.natDegreeIdentity) (m := f.inlInProof_13) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.expBound 2 = f.k * f.expBound 0 + (e + 1) * f.expBound 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := castAddNatAdd_2 _ (xMemSubmoduleSubfield (coeffGtAdd f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [stepIdentity_8]) (by linarith only [hExpBoundIdentity_3]) fun v => by linarith only [order v])
  have t₂ := hAevalGt_6 _ (xMemSubmoduleSubfield (submoduleSubfieldGtAdd (submoduleSubfieldGtAdd (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous hU) 2) hN) (submoduleSubfieldGtAdd (mvPolynomialNeIsHomogeneous hl) (mvPolynomialNeIsHomogeneous hl')))
    (by push_cast; linarith only [stepIdentity_8, e₁, k₁]) (by push_cast; linarith only [hExpBoundIdentity_3])
    fun v => by push_cast; linarith only [order v, pairwiseEqInjOn v])
  have s₀ := symbolMemSubmodule_2 (p := p) (k := symbolInProof r) (by omega) FrameTopSideSideData.hNeBoundedDegree f
    (qMemDep_5 (by rw [pp]; linarith only [stepIdentity_8, e₁, k₁]) (mulMemDep dBImpl
      (add_mem (mulMemDep (powMemDep hSymbol_72 p) dl₁) (mulMemDep (powMemDep hSymbol_73 p) hSymbol_63))))
  have s₁ := symbolMemSubmodule (p := p) (k := symbolInProof r) (by omega) FrameTopSideSideData.hNeBoundedDegree f
    (qMemDep_5 (by rw [mul_add, pp]; linarith only [stepIdentity_8, e₁, k₁]) (mulMemDep dBImpl (powMemDep (mulMemDep hSymbol_72 hSymbol_73) p)))
  rw [← powerSeriesIdentity_3 hs hp] at s₀
  rw [← coeffIdentity_46] at s₁
  have key := coeffIdentity_2 hs hp (symbol p 2 (f.sizeZMod 2) ^ (e + 1))
    (symbol p 2 (f.sizeZMod 0) ^ f.k * symbol p 2 (f.sizeZMod 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.mvPolynomialIdentity * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : PrimeFieldClosure p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (PrimeFieldClosure p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, natDegreeLtDerivative, sumEqRange _ _ _ _ key hW]
  exact sum

end Arithmetic.Flat.SlopeTwoReduction.HomFalseNeTrueTheory
