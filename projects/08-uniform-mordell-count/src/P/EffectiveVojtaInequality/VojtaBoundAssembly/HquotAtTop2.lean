module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.HunitPrimeSpectrum
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.NotAlgebraicIndependent
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.LangImpl
open AbcStatement NumberField Height MvPolynomial Module Filter

private theorem atTopBoundedDegree {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, Bounded g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem mvPolynomialBoundedDegree (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hmonImpl : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hHImpl h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hmonImpl H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hmonImpl H' hHImpl a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem aevalDistinct_4 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have aevalEqEvalEval : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := aevalEqEvalEval r hr
  obtain ⟨b, rfl⟩ := aevalEqEvalEval s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem valueEqZero_105 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem monicEqZero {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra hNeInProof
  have hZImpl : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => hNeInProof ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (hZImpl.extendScalars ℚ)).2 hy

private theorem isAlgebraicAdjoin_12 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem existsAlgebraicIndependentIs (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := isAlgebraicAdjoin_12 P.hIntermediateFieldEqTop
  obtain ⟨t, htsImpl, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset htsImpl).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have hembImpl : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact LastSumUnivCastSuccTheory.notAlgebraicIndependent_2 P.aevalEqPolynomial _ (hT.1.comp emb hembImpl)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact valueEqZero_105 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.aevalEqPolynomial
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.aevalEqPolynomial, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => htsImpl u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have hxTImpl : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [hxTImpl]
    exact hT.1.comp e e.injective
  · rw [hxTImpl, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

theorem hquotAtTop : ArithmeticEffectiveFormCondition_16 := by
  intro e coeffEqSupport hL P m f hn hf hind F _ _ B
  classical
  obtain ⟨T, hT, halg⟩ := existsAlgebraicIndependentIs P
  let 𝒞 := (PairForm.hunitPrimeSpectrum P m 0 (P.n + 1) f hf).some
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, QuotOfSize g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := aevalDistinct_4 P.hIntermediateFieldEqTop w
    exact ((atTopBoundedDegree a).and (atTopBoundedDegree a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, AlgOfSize g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, hH0, hH⟩ := monicEqZero (halg (P.x l))
    exact (atTopBoundedDegree H).mono fun g h => ⟨H, hH0, h, hH⟩
  obtain ⟨g, ⟨hM, hrel, boundedDegree_141⟩, ⟨hC, hsr, hc, hu⟩, hfq⟩ : ∃ g, (P.M + P.r ≤ g ∧
      (∀ l, AlgOfSize g (P.x ∘ T) (P.x l)) ∧ ∀ j, Bounded g (P.g j)) ∧
      (m + 0 + (P.n + 1) + 𝒞.measurableSetLeVolume + 𝒞.algebraMapIff + 𝒞.den ≤ g ∧
        (∀ t, Bounded g (𝒞.s t) ∧ Bounded g (𝒞.r t)) ∧ (∀ t i a, Bounded g (𝒞.c t i a)) ∧
        ∀ t a l i, QuotOfSize g P.x (𝒞.u t a l i)) ∧ ∀ i, QuotOfSize g P.x (f i / f 0) :=
    (((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => atTopBoundedDegree (P.g j)))).and (((eventually_ge_atTop _).and
      ((eventually_all.2 fun t => (atTopBoundedDegree _).and (atTopBoundedDegree _)).and
      ((eventually_all.2 fun t => eventually_all.2 fun i => eventually_all.2 fun a =>
        atTopBoundedDegree _).and
      (eventually_all.2 fun t => eventually_all.2 fun a => eventually_all.2 fun l =>
        eventually_all.2 fun i => hquot _)))).and (eventually_all.2 fun i => hquot _))).exists
  set H₀ : ℝ := finrank ℚ F * (e g * B + coeffEqSupport g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set j₀ : Fin P.n := ⟨0, hn⟩
  have htrImpl : Transcendental ℚ (P.x (T j₀)) := hT.transcendental j₀
  set q : P.K := ∏ a ∈ hfin.toFinset, Polynomial.aeval (P.x (T j₀)) (minpoly ℚ a)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ h =>
    htrImpl ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  have hS := mvPolynomialBoundedDegree (Fin P.n) (e g)
  let gen : Set P.K := Set.range P.x ∪ Set.range f ∪
    insert q⁻¹ ((fun H => (aeval P.x (rename T H))⁻¹) '' {H | Bounded (e g) H})
  have hgen : gen.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union ((hS.image _).insert _)
  let U : P.SubalgebraPairData f := ⟨Algebra.adjoin ℚ gen, ⟨hgen.toFinset, by rw [hgen.coe_toFinset]⟩,
    fun i => Algebra.subset_adjoin (by simp [gen]), fun i => Algebra.subset_adjoin (by simp [gen])⟩
  refine ⟨U, fun φ => not_le.1 fun hB => ?_⟩
  let z : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩
  let y : Fin (P.M + 1) → F := fun i => φ (z i)
  have hvalImpl : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, ((aeval z Q : U.A) : P.K) = aeval P.x Q :=
    fun Q => comp_aeval_apply (f := z) (U.A.val.restrictScalars ℤ) Q
  have hφ : ∀ Q : MvPolynomial (Fin (P.M + 1)) ℤ, φ (aeval z Q) = aeval y Q :=
    fun Q => comp_aeval_apply (f := z) (φ.restrictScalars ℤ) Q
  have hunit : ∀ w : U.A, (w : P.K) ≠ 0 → (w : P.K)⁻¹ ∈ U.A → φ w ≠ 0 := fun w hNeInProof hmem h => by
    have h1 : (⟨_, hmem⟩ : U.A) * w = 1 := Subtype.ext (by simp [inv_mul_cancel₀ hNeInProof])
    have h2 := congrArg φ h1
    rw [map_mul, h, mul_zero, map_one] at h2
    exact zero_ne_one h2
  have hspec : Specialises P.x y := fun Q hQ => by
    rw [← hφ, show aeval z Q = 0 from Subtype.ext (by rw [hvalImpl, hQ]; rfl), map_zero]
  rcases hL g P T m f 𝒞 ⟨hM, hT, hrel, boundedDegree_141⟩ ⟨hC, hsr, hc, hu⟩ hind hfq F y hspec with
    ⟨H, hH0, carrierInProof_20, hH⟩ | hineq
  · refine hunit (aeval z (rename T H)) ?_ ?_ (by rw [hφ, aeval_rename]; exact hH)
    · rw [hvalImpl, aeval_rename]
      have hZImpl := hT.restrictScalars (algebraMap ℤ ℚ).injective_int
      exact fun h => hH0 (hZImpl.eq_zero_of_aeval_eq_zero H h)
    · rw [hvalImpl]
      exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨H, carrierInProof_20, rfl⟩))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd] at hineq
  have hy : logHeight y ≤ H₀ := by
    calc logHeight y ≤ _ := hineq
      _ ≤ ((e g : ℝ) * B + coeffEqSupport g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F := by
        gcongr
      _ = H₀ := mul_comm _ _
  have hy₀ : y 0 = 1 := by
    simp only [y, z, P.x_zero]
    exact map_one φ
  obtain ⟨j, hj⟩ := (Fin.exists_succ_eq (x := T j₀)).2 fun h =>
    htrImpl (by rw [h, P.x_zero]; exact isAlgebraic_one)
  have hcons : (Fin.cons 1 (Fin.tail y) : Fin (P.M + 1) → F) = y := by
    rw [← hy₀]
    exact Fin.cons_self_tail y
  have hmem : y (T j₀) ∈ hfin.toFinset := by
    have h := LastSumUnivCastSuccTheory.logHeightCons (Fin.tail y) j
    rw [hcons] at h
    rw [Set.Finite.mem_toFinset, ← hj]
    exact h.trans hy
  set adjoinMembership : U.A := ∏ a ∈ hfin.toFinset, Polynomial.aeval (z (T j₀)) (minpoly ℚ a)
  have hqA : (adjoinMembership : P.K) = q := by
    change U.A.val adjoinMembership = q
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  refine hunit adjoinMembership (by rw [hqA]; exact hq)
    (by rw [hqA]; exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero hmem ?_
  rw [← Polynomial.aeval_algHom_apply]
  exact minpoly.aeval ℚ _

end Arithmetic.V.EffectiveForm.LangImpl
