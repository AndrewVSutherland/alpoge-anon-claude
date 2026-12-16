module
public import P.ThetaIntegralModels.GenericSmoothness.TrdegBound
public import P.ThetaIntegralModels.GenericSmoothness.ExpExpMembership
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomialNeEqn

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

namespace GenRootAlgebraMapWeightedData

variable (P : GenRootAlgebraMapWeightedData g M)

abbrev adjoinRootMaximalIdeal : Type := MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3

theorem idealIffAeval (G : MvPolynomial P.CardCarrier ℤ) : G ∈ P.idealIdentity_3 ↔ aeval P.cardCarrier G = 0 :=
  RingHom.mem_ker

private theorem mvPolynomialMemIntermediateField (G : MvPolynomial P.CardCarrier ℤ) {S : Set (FractionRingSubalgebraOpensCarrier g)}
    (hS : Set.range P.cardCarrier ⊆ S) : aeval P.cardCarrier G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem algebraMapMemIntermediateField_2 {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) {S : Set (FractionRingSubalgebraOpensCarrier g)}
    (hS : Set.range P.cardCarrier ⊆ S) : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.totalDegreeEqAeval_3 hF
  have h := P.mvPolynomialMemIntermediateField G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem matrixMemAdjoin_2 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) {F : subalgebraOpens g}
    (hF : F ∈ subalgebraSubalgebraOpens g M) {S : Set (FractionRingSubalgebraOpensCarrier g)} (hS : Set.range P.cardCarrier ⊆ S) :
    ((Matrix.of fun a j : arithmeticAbelianHeights_4 g => derivationInProof_16 a (P.cardCarrier (Sum.inl (f j)))).updateCol i
      fun a => derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : arithmeticAbelianHeights_4 g => derivationInProof_16 a (P.cardCarrier (Sum.inl (f j)))).updateCol i
      (fun a => derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F)) =
      Matrix.of fun a j => derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
        (Function.update (fun s => expInProof_5 M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, cardCarrier]
  rw [heq, matrixEqAlgebraMap]
  exact P.algebraMapMemIntermediateField_2 (subalgebraOpensMembership_3 hF f i) hS

private theorem injectiveInProof_182 {c : ℕ} (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    {f : Frame g M} (hf : W f ∉ P.idealIdentity_3) : Function.Injective f := by
  intro i j hij
  by_contra hNeInProof
  apply hf
  rw [idealIffAeval, hW]
  have h := matrixEqAlgebraMap (fun s => expInProof_5 M (f s))
  rw [Matrix.det_zero_of_column_eq hNeInProof (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_5 fun s => expInProof_5 M (f s)) = 0
  rw [← h, mul_zero]

private theorem etaleInProof_5 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem mvPolynomialEqRange_5 {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem mvPolynomialNeEqn (hfin : SubalgebraOpensSubmoduleCondition g M) (htrImpl : TrdegCardCondition g M)
    (hradImpl : ExpIdealCondition g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (etaleInProof_14 : ∀ f, (W f).IsWeightedHomogeneous P.expBound (arithmeticAbelianHeights_2 g))
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (isHomogeneousTotalDegree_4 : ∀ E, (D E).IsWeightedHomogeneous P.expBound (g + 2))
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (etaleInProof_15 : ∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g))
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ,
      (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
        aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n)) :
    ∃ (a : ℤ) (m : ℕ) (chartImpl : Fin m → Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((chartImpl α).2.1 i) : P.CardCarrier))ᶜ : Finset P.CardCarrier) →
        MvPolynomial P.CardCarrier ℤ)
      (Δ : Fin m → MvPolynomial P.CardCarrier ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.idealIdentity_3) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.expBound e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((chartImpl α).2.1 i) : P.CardCarrier))ᶜ : Finset P.CardCarrier) =>
          pderiv (j : P.CardCarrier) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.idealIdentity_3, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (chartImpl α).2.1 ∉ P.idealIdentity_3 ∧ D (chartImpl α).2.2 ∉ P.idealIdentity_3 ∧
        C a * (ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : arithmeticAbelianHeights_4 g => algebraMap P.adjoinRootMaximalIdeal
          (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl (f i)))) :
        MvPolynomial (arithmeticAbelianHeights_4 g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M) // t x ∉ P.idealIdentity_3}
  have hIdealIdentityIdentity_5 : ∀ l : Φ, W l.1.2.1 ∉ P.idealIdentity_3 := fun l h => l.2 (P.idealIdentity_3.mul_mem_left _ h)
  have hRealIdentity_4 : ∀ l : Φ, D l.1.2.2 ∉ P.idealIdentity_3 := fun l h =>
    l.2 (P.idealIdentity_3.mul_mem_right (W l.1.2.1) (P.idealIdentity_3.mul_mem_left (ch l.1.1) h))
  let fr : Φ → arithmeticAbelianHeights_4 g ↪ P.CardCarrier := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.injectiveInProof_182 W hW (hIdealIdentityIdentity_5 l))⟩
  have hvalImpl : ∀ l : Φ, aeval P.cardCarrier (t l.1) ≠ 0 := fun l h => l.2 ((P.idealIffAeval _).2 h)
  let t' : Φ → FractionRingSubalgebraOpensCarrier g := fun l => (aeval P.cardCarrier (t l.1))⁻¹
  have ht' : ∀ l, aeval P.cardCarrier (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (hvalImpl l)
  let S : Φ → Set (FractionRingSubalgebraOpensCarrier g) := fun l => insert (t' l) (Set.range P.cardCarrier)
  have hsub : ∀ l, Set.range P.cardCarrier ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → FractionRingSubalgebraOpensCarrier g := fun l =>
    (c : FractionRingSubalgebraOpensCarrier g) * aeval P.cardCarrier (ch l.1.1) * aeval P.cardCarrier (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.mvPolynomialMemIntermediateField _ (hsub l)))
      (P.mvPolynomialMemIntermediateField _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hmat : ∀ l : Φ, (Matrix.of fun a j => derivationInProof_16 a (P.cardCarrier (fr l j))) =
      Matrix.of fun a j : arithmeticAbelianHeights_4 g => derivationInProof_16 a (P.cardCarrier (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have hdetImpl : ∀ l, w l * (Matrix.of fun a j => derivationInProof_16 a (P.cardCarrier (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : arithmeticAbelianHeights_4 g => derivationInProof_16 a (P.cardCarrier (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => derivationInProof_16 a
          (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) ((fun s => expInProof_5 M (l.1.2.1 s)) j)) := by
      ext a j; simp [cardCarrier]
    rw [hmat, hm, matrixEqAlgebraMap]
    have hf : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_5 fun s => expInProof_5 M (l.1.2.1 s)) =
        algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.cardCarrier (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.cardCarrier (D l.1.2.2) * aeval P.cardCarrier (W l.1.2.1) * t' l) *
        aeval P.cardCarrier (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.mvPolynomialMemIntermediateField _ (hsub l)) (P.mvPolynomialMemIntermediateField _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => derivationInProof_16 a (P.cardCarrier (fr l j))).updateCol i
      fun a => derivationInProof_16 a (P.cardCarrier v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [hmat]
    rcases v with b | y
    · exact P.matrixMemAdjoin_2 l.1.2.1 i (expMembership_3 M b) (hsub l)
    · obtain ⟨nn, hnn, hAevalDistinct_9⟩ := hch l.1.1
      obtain ⟨hfieldImpl, hint⟩ := P.aevalMemIsIntegral (X (Sum.inr y))
      rw [aeval_X] at hfieldImpl hint
      obtain ⟨m, hm⟩ := algebraMapMembership_14 hfin htrImpl hradImpl hnn hfieldImpl hint
      obtain ⟨F, hF, hFeqImpl⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M nn) with linearMapCharpoly
      have hF' : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F = P.cardCarrier (Sum.inr y) * χ ^ m := by
        rw [← hFeqImpl]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply hvalImpl l
        simp only [t, map_mul, hAevalDistinct_9, h0, zero_mul]
      have hAdjoinIdentity_6 : χ ∈ Algebra.adjoin ℚ (S l) := hAevalDistinct_9 ▸ P.mvPolynomialMemIntermediateField _ (hsub l)
      have hCompContDiffOnIdentity : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := hAevalDistinct_9 ▸ hinv l
      have hOptionEquivLeftEqBy : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => derivationInProof_16 a (P.cardCarrier (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => derivationInProof_16 a (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F)) +
          (-(χ⁻¹ ^ m * ((m : FractionRingSubalgebraOpensCarrier g) * P.cardCarrier (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => derivationInProof_16 a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(derivationInProof_16 a (P.cardCarrier (Sum.inr y)))) * hOptionEquivLeftEqBy
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem hCompContDiffOnIdentity m) (P.matrixMemAdjoin_2 _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem hCompContDiffOnIdentity m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem hAdjoinIdentity_6 _))))
          (P.matrixMemAdjoin_2 _ i (subalgebraOpensMembership_4 M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, hConeMemRange, hhom, hChartEqn_2, hspanImpl, hdvd, hrad', het⟩ :=
    AwayLocalizationTheory.mvPolynomialNeEqn_2 (K := ℚ) (H := FractionRingSubalgebraOpensCarrier g) (ι := arithmeticAbelianHeights_4 g) P.expBound P.cardCarrier
      P.idealIdentity_3 P.idealIffAeval (fun G hG m => P.weightedHomogeneousComponentMem hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((etaleInProof_15 l.1.1).mul (isHomogeneousTotalDegree_4 l.1.2.2)).mul (etaleInProof_14 l.1.2.1)⟩) t' ht'
      (fun _ a => derivationInProof_16 a) w hw hdetImpl hs (P.trdegBound_2 htrImpl)
  have hUnivGtInl : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.CardCarrier))ᶜ :
      Finset P.CardCarrier) → MvPolynomial P.CardCarrier ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.CardCarrier))ᶜ :
        Finset P.CardCarrier) => pderiv (j : P.CardCarrier) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.CardCarrier) =>
        pderiv (j : P.CardCarrier) (eqn α i)).det :=
    fun α => mvPolynomialEqRange_5 (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose hrangeHdet hrange hdet' using hUnivGtInl
  refine ⟨a, n, fun α => (frame α).1, hrangeHdet, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : hrangeHdet α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact hConeMemRange α j
  · intro α
    rw [hdet' α]
    exact hChartEqn_2 α
  · intro α G hG
    rw [hrange α]
    exact hspanImpl α G hG
  · intro α
    exact ⟨hIdealIdentityIdentity_5 _, hRealIdentity_4 _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.idealIdentity_3
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.idealIdentity_3.mul_mem_left _ hx))
    · exact hrad' ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.idealIdentity_3
    · have h0 : Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.idealIdentity_3.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.idealIdentity_3 (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact etaleInProof_5 _
    · exact het ⟨(k, f, E), hx⟩

end GenRootAlgebraMapWeightedData

end Arithmetic.AbelianHeights
