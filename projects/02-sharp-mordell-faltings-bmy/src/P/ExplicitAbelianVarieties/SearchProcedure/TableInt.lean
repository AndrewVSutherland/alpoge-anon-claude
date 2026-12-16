import P.ExplicitAbelianVarieties.Polarizations.FactorialGt
import P.ExplicitAbelianVarieties.Polarizations.FactorialGt2
import P.ExplicitAbelianVarieties.SearchProcedure.IsPrimitiveRootIdentity
import P.ExplicitAbelianVarieties.SearchProcedure.NumberFieldBasisCondition2
import P.ExplicitAbelianVarieties.Polarizations.PowGt
import P.ExplicitAbelianVarieties.SearchProcedure.ExistsOut
import P.ExplicitAbelianVarieties.SearchProcedure.TrueGt

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open AckCondition Finset Module

variable {n : ℕ} {K : intermediateFieldInProof_5} {β : Basis (Fin n) ℚ K}

theorem wIdentity_32 {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (DepSubalgebraEndDegreeDepData f)} {κ : Fin n →
    DepSubalgebraEndDegreeDepData f}
    {L : Finset (ExplicitConstantsFormCarrier n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : OverSpecGrpData K,
      XIdentityGetCondition (x.2.2.subInProof_8 β) A →
      (RealZMODConditionCondition Z κ q d x y ↔ XIdentityGetCondition (y.2.2.subInProof_8 β) A)) (A : OverSpecGrpData K) :
    ((∃ x ∈ L, XIdentityGetCondition (x.2.2.subInProof_8 β) A) → ∃ w ∈ explicitConstantsForm_7 Z κ q d L, XIdentityGetCondition (w.subInProof_8 β) A) ∧
      ∀ w ∈ explicitConstantsForm_7 Z κ q d L, ∀ w' ∈ explicitConstantsForm_7 Z κ q d L, XIdentityGetCondition (w.subInProof_8 β) A →
        XIdentityGetCondition (w'.subInProof_8 β) A → w = w' := by
  classical
  simp only [explicitConstantsForm_7, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | XIdentityGetCondition (x.2.2.subInProof_8 β) A} (·.2.2.encodableEncode) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact ExplicitConstantsFormImpl.injectiveExplicitConstantsForm ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem wIdentity_33 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodableEncode β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : NumberFieldFinrankCondition_54 (fun _ => b + n) D)
    (valuationBound_2 : NumberFieldFinrankCondition_51 (fun _ => b + n) Q W) (hg : g ≤ b) (hν : factorialNatAbs T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (denseInProof_5 g q d).factorial = k)
    (hH : W ν k + 2 * denseInProof_2 g k ^ 2 = H) {out}
      (eq : explicitConstantsForm_2 (explicitConstantsForm_5 T δ g k q d H (blockSizeLamIdentity T H)) = out) :
    (∀ w ∈ out, ∃ A : OverSpecGrpData K, topologicalKrullDimUnbotD A = g ∧ AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧
      XIdentityGetCondition (w.subInProof_8 β) A) ∧ ∀ A : OverSpecGrpData K,
      (topologicalKrullDimUnbotD A = g → AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ w ∈ out, XIdentityGetCondition (w.subInProof_8 β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, XIdentityGetCondition (w.subInProof_8 β) A → XIdentityGetCondition (w'.subInProof_8 β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := isPrimitiveRootIdentity_2 (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (trueGt_2 table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    isAdmissibleEncodableEncode (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ notGeLeOfDvdMem table)
    (fun p _ ι l => (encodableEncodeIdentity table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, factorialNatAbs]
    omega
  have metricStrictBound := (discrLeFinrank table).trans hν.le
  have above {A : OverSpecGrpData K} (good : AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A) : DimCondition_2 (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (encodableEncodeIdentity table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have rootIff_2 (x) (hx : x ∈ rangeBiUnion g k κ q T δ H (blockSizeLamIdentity T H) ζ) :
    ∃ (c : _) (A : OverSpecGrpData K), x.OriginValueCondition φ β c ∧
      c.IsAdmissibleImpl K ν ∧ c.AtTopMeasureCondition (φ ζ) q (denseInProof_5 g q d) ∧ c.DenMinpolyCondition A ∧ topologicalKrullDimUnbotD A = g ∧
        AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A :=
    have ⟨c, hasImpl, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, hValidSmall, _⟩ := valid.existsDim
    ⟨c, A, hasImpl, valid, deep, hValidSmall, dim, dim.trans_le hg,
      (iffEncodableEncode int valid nine hValidSmall).1 ⟨two, three⟩⟩
  have key := wIdentity_32 (β := β) (Z := degreeLeFinrank f (blockSizeLamIdentity T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, hasImpl, valid, deep, a, -, good⟩ := rootIff_2 x hx
    obtain ⟨c', B₀, hasDerivAtGtSingle, valid', hValidRootIff, a', -⟩ := rootIff_2 y hy
    have i := hasImpl.2.2 A₀ a
    have i' := hasDerivAtGtSingle.2.2 B₀ a'
    exact (real.condIffInjectiveInjective hκ hasImpl hasDerivAtGtSingle).trans ⟨fun l =>
      (i'.originPoints (valuationBoundLink K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep hValidRootIff a a' l)).originPoints (p.isomorphicInProof_2 i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg metricStrictBound (hg.trans le_self_add) (above good) valid valid' deep hValidRootIff a a'
          ((p'.originPoints (i.isomorphicInProof_2 p)).isomorphicInProof_2 i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, hasImpl, -, -, a, dim, good⟩ := rootIff_2 x (mem_filter.1 hx).1
    exact ⟨A, dim, good, hasImpl.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      valuationBound_2 K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg metricStrictBound (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (iffEncodableEncode int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem tableInt_2 : NumberFieldBasisCondition_2 := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : MatrixCondition_6 (b + n) ν (towerConstFactorial (b + n) ν (factorialRange e C (b + n))) :=
    submoduleMvPolynomial_4 (mulNeZeroTwoNeZeroGt h) (factorialDivisibility_2 e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    wIdentity_33 table δ₀ int (factorialGt s).powGt_9 (factorialGt_2 s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (factorialDivisibility_3 _ _) rfl rfl rfl
      rfl
  simp only [explicitConstantsForm_3, explicitConstantsForm_8, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.isomorphicInProof_2 a).trdegEqAlgebraicIndependent.trans (i.trdegEqAlgebraicIndependent.trans (b.isomorphicInProof_2 p').trdegEqAlgebraicIndependent)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.originPoints i)

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
