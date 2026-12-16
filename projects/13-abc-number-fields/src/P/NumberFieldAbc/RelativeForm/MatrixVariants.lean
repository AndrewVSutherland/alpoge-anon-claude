import P.NumberFieldAbc.RelativeForm.Tangent

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem aevalIdentity_152 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem derivationPderivIdentity_2 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    derivationPderiv c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [derivationPderiv, pderiv_X, Pi.single_apply]

theorem derivationPderivEqDerivation (c : 𝓛.γ → k) (w : ArithmeticRelativeFormCarrier 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    derivationPderiv c (valuationIdentity_4 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, derivationInProof_2 c a (pderiv (.inr m) P) * ∑ l,
          aeval (valuationIdentity_4 𝓛 a ξ) (pderiv l (coordImpl 𝓛 a ξ m)) * w l := by
  classical
  have hvImpl : (fun n => derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordImpl 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [derivationEqAeval]
    exact aevalEqElim 𝓛 a ξ c
  rw [lift, derivationPderivEqAeval, hvImpl, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, derivationPderivEqZero_2, mul_zero, Finset.sum_const_zero,
      zero_add,
    derivationPderivEqAeval_2, derivationEqAeval]

theorem aevalIdentity_367 {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hvImpl : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (valuationIdentity_4 𝓛 a ξ) (pderiv l (coordImpl 𝓛 a ξ m)) * tangentImpl 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, aevalIdentity_152, hvImpl]
    rfl
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvPolynomialInProof_197, aevalIdentity_152, tangentImpl, Sum.elim_inr,
      Equiv.apply_symm_apply, variantsInProof]

theorem derivationEqAeval_5 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    derivationInProof_2 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, derivationEqAeval, aeval_rename]
  rfl

theorem derivationPderivEqZero (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hvImpl : UnivDerivationCondition 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : VariantsImpl 𝓛 a ξ) : derivationPderiv c (valuationIdentity_4 𝓛 a ξ) (tangentImpl 𝓛 a ξ v i)
        (matrixCard 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [matrixCard, derivationPderivEqDerivation]
    simp only [aevalIdentity_367 ξ hvImpl.1]
    exact hvImpl.2 i u.1 u.2
  · rw [matrixCard, derivationPderivIdentity, derivationPderivEqZero_3, mvPolynomialInProof_197, rename_X, derivationPderivIdentity_2]
    simp [tangentImpl, variantsInProof]
  · rw [matrixCard, derivationPderivIdentity, derivationPderivEqDerivation, mvPolynomialInProof_197, rename_X, derivationPderivIdentity_2]
    simp only [aevalIdentity_367 ξ hvImpl.1, derivationEqAeval_5]
    simp [tangentImpl, variantsInProof]

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory

end

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def matrixVariants (c : 𝓛.γ → k) : Matrix (VariantsImpl 𝓛 a ξ) (VariantsImpl 𝓛 a ξ) k :=
  fun δ δ' => derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ'))) (matrixCard 𝓛 a ξ δ))

omit [Field k] in
theorem aevalIdentity_292 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem derivationIdentity_72 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationPderiv c x (fun l => if l = n then 1 else 0) P =
        derivationInProof_2 c x (pderiv (.inr n) P) := by
  simp [derivationPderiv]

theorem aevalIdentity_350 (m : Fin d) (u : UnivCarrier 𝓛) :
    aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr ((cardOnePoint_2 𝓛 a ξ).symm (.inl u))) (coordImpl 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hNeInProof : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ univMembership_2 𝓛 j)
    rw [coordEqInl, pderiv_X, if_neg hNeInProof]
    simp [Pi.single_apply]
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨m, h⟩, mvPolynomialInProof_197]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem aevalEqZero_45 (m : Fin d) (ε : Unit ⊕ AevalCarrier a ξ) :
    aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr ((cardOnePoint_2 𝓛 a ξ).symm (.inr ε))) (coordImpl 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, pderiv_X]
    simp [Pi.single_apply]
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨m, h⟩, mvPolynomialInProof_197]
    simp [pderiv_X, Pi.single_apply]

theorem derivationIdentity_68 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : VariantsImpl 𝓛 a ξ) :
    derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, derivationInProof_2 c a (pderiv (.inr m) P) *
        aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ)) (coordImpl 𝓛 a ξ m)) := by
  classical
  rw [← derivationIdentity_72, derivationPderivEqDerivation]
  simp only [aevalIdentity_292]

theorem matrixVariants_5 (c : 𝓛.γ → k) (u u' : UnivCarrier 𝓛) :
    matrixVariants (a := a) ξ c (.inl u) (.inl u') = derivationInProof_2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [matrixVariants, matrixCard, derivationIdentity_68]
  simp only [aevalIdentity_350, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem matrixVariants_4 (c : 𝓛.γ → k) (u : UnivCarrier 𝓛) (ε : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [matrixVariants, matrixCard, derivationIdentity_68]
  simp [aevalEqZero_45]

theorem matrixVariants_3 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [matrixVariants, matrixCard, mvPolynomialInProof_197, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [matrixVariants, matrixCard, map_sub, map_sub, derivationIdentity_68]
    simp only [aevalEqZero_45, mul_zero, Finset.sum_const_zero, sub_zero, mvPolynomialInProof_197,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem matrixNeZero_58 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) :
    (Matrix.of fun u u' : UnivCarrier 𝓛 => derivationInProof_2 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hInlIdentity_3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hInlIdentity_3 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderivEqAeval_2, aevalIdentity_15, dif_neg u.2, mul_comm]

theorem matrixVariants_2 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) :
    (matrixVariants (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (matrixVariants (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact matrixVariants_4 ξ c u ε
  have memComplSingletonIff_2 : (matrixVariants (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, matrixVariants_3, Matrix.one_apply]
  have h11Impl : (matrixVariants (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : UnivCarrier 𝓛 =>
      derivationInProof_2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact matrixVariants_5 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (matrixVariants (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      memComplSingletonIff_2, Matrix.det_one, mul_one,
    h11Impl]
  exact matrixNeZero_58 c hS

theorem aevalEqDerivation_5 (c : 𝓛.γ → k) (i j : Fin (uNeFinrank 𝓛 a ξ)) :
    aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (Sum.inr j : ArithmeticRelativeFormCarrier 𝓛 a ξ)
        (subst c (matrixCard 𝓛 a ξ (cardOnePoint_2 𝓛 a ξ i)))) =
      derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr (.inr j)) (matrixCard 𝓛 a ξ (cardOnePoint_2 𝓛 a ξ i))) := by
  classical
  rw [pderivEqAeval_2, aevalIdentity_15]

theorem aevalNeZero_13 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) :
    aeval (valuationIdentity_4 𝓛 a ξ) (Arithmetic.V.GrowthSteps.matrixDependent fun j => subst c ((supportMatrix 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [Arithmetic.V.GrowthSteps.matrixDependent, AlgHom.map_det]
  have hE : (aeval (valuationIdentity_4 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((supportMatrix 𝓛 a ξ).ρ i))) =
      (matrixVariants (a := a) ξ c).submatrix (cardOnePoint_2 𝓛 a ξ) (cardOnePoint_2 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        matrixVariants,
      Equiv.symm_apply_apply]
    exact aevalEqDerivation_5 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact matrixVariants_2 ξ c hS

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory

end

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.WittVectorMethod.NumberFieldSide

theorem renameIdentity_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem subLeAdd_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P - Q) ≤
    supportCoeff P + supportCoeff Q := by
  rw [sub_eq_add_neg]
  exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffIdentity])

theorem mvPolynomialInProof_78 {σ : Type} (n : σ) : MatrixDerivationCondition 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, supportCoeffLeNatAbs]
  norm_num

theorem mvPolynomialInProof_523 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    MatrixDerivationCondition 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (subLeAdd_3 _ _).trans ?_⟩
  rw [X, C_apply, supportCoeffLeNatAbs, supportCoeffLeNatAbs]
  norm_num
  omega

theorem aevalLeSupportCoeff {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, MatrixDerivationCondition 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded b P) :
    (aeval Φ P).totalDegree ≤ b ∧ supportCoeff (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aevalLeSum Φ hΦ m _).1.trans (hm m hm'))
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aevalLeSum Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem coordInProof_12 (l : Fin d) : MatrixDerivationCondition 2 1 (coordImpl 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl]
    exact mvPolynomialInProof_78 _
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨l, h⟩, mvPolynomialInProof_197]
    exact mvPolynomialInProof_523 _ (shiftLeOne a l)

theorem elimGtInl (m : 𝓛.γ ⊕ Fin d) :
    MatrixDerivationCondition 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordImpl 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ArithmeticRelativeFormCarrier 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact mvPolynomialInProof_78 _
  · have h := coordInProof_12 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, renameIdentity_3 Sum.inr_injective]; exact h.2⟩

theorem liftLeSupportCoeff {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ supportCoeff (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aevalLeSupportCoeff _ (elimGtInl 𝓛 a ξ) hP

theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : Bounded b P) : Bounded b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (renameIdentity_3 hf P).trans_le hP.2⟩

theorem boundedDegreeMatrixCard {g e : ℕ} (hg : 𝓛.CardNatAbsCondition g) (equivFinInProof_5 : e ≤ g) (hξ : ∀ i, Bounded e (ξ i))
    (δ : VariantsImpl 𝓛 a ξ) :
    Bounded (2 * g + 1) (matrixCard 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := liftLeSupportCoeff 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [matrixCard, mvPolynomialInProof_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs, supportCoeffEqOne]
    omega
  · have h := liftLeSupportCoeff 𝓛 a ξ (boundedDegreeRename Sum.inr_injective (hξ z.1))
    rw [matrixCard, mvPolynomialInProof_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs]
    have := (h.2.trans (h2 e equivFinInProof_5))
    simp only [Int.natAbs_one]
    omega

theorem supportMatrix_2 {g e : ℕ} (hg : 𝓛.CardNatAbsCondition g) (equivFinInProof_5 : e ≤ g) (hξ : ∀ i, Bounded e (ξ i)) :
    (supportMatrix 𝓛 a ξ).CardNatAbsCondition (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [supportMatrix], by simp [supportMatrix]⟩,
    fun j => boundedDegreeMatrixCard 𝓛 a ξ hg equivFinInProof_5 hξ (cardOnePoint_2 𝓛 a ξ j)⟩

theorem boundedDegreeEqAeval_2 {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded e (ξ i)) (l : ArithmeticRelativeFormCarrier 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded e P ∧ valuationIdentity_4 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [valuationIdentity_4]⟩
    have := (mvPolynomialInProof_78 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [valuationIdentity_4, Sum.elim_inr]
    rcases cardOnePoint_2 𝓛 a ξ j with u | _ | z
    · have hs := mvPolynomialInProof_523 u.1 (t := -shift a u.1) (by simpa using shiftLeOne a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [variantsInProof_2]
    · exact ⟨1, ⟨by simp, by rw [← supportCoeff, supportCoeffEqOne]; exact Nat.one_le_two_pow⟩, by
          simp [variantsInProof_2]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory

end
