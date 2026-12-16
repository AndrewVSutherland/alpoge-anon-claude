import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace SumTmulBasisLeftEqZeroEqReprBasisTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem algebraMapIdentity_227 [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem isAlgebraicGtCoord [IrreducibleSubmoduleCondition k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : IrreducibleSubmoduleCondition k F).heightOneSpectrumEqAsIdeal
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem qNePolynomial_5 [IrreducibleSubmoduleCondition k F] [IsAlgClosed k] (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3)
    (P : PlaceImpl k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.valuationIdentity (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.valuationIdentity (Polynomial.aeval g q) = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C]
    exact ⟨(map_ne_zero _).mpr hc, hC k F P _ hc⟩
  | succ n ih =>
    intro q hn hq
    have hDegreeOfIdentity : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hDegreeOfIdentity
    have hdivImpl := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdivImpl
      exact hq hdivImpl.symm
    have hdegImpl : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [hdivImpl, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ hdegImpl hq'
    rw [← hdivImpl, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem existsAlgebraMap_2 [IrreducibleSubmoduleCondition k F] (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hP : PlaceValuationIdentityCondition_5) (P : PlaceImpl k F) {g : F} (hg : P.oneLeFinrank 0 g) :
    ∃ c : k, P.oneLeFinrank 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : IrreducibleSubmoduleCondition k F).isAlgClosedInProof
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := algebraMapIdentity_227 halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have hgcImpl : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.valuationIdentity (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have hNeInProof : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.oneLeFinrank 0 (g - algebraMap k F c) := P.subEqAddNeg hM hA hg (P.algebraMapInProof_4 hC c)
    have h2 := (P.valuationIdentityIff hNeInProof).mp h0
    have h3 : ¬ 1 ≤ P.valuationIdentity (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨hNeInProof, by omega⟩
  have := isAlgebraicGtCoord (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.aevalIff_4
  have hcoefImpl : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.valuationIdentity (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hq0Impl : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.valuationIdentity (a : F) = 0
    rw [← hq]
    exact qNePolynomial_5 hM hC P hgcImpl _ q rfl hq0Impl
  have hz := P.evalIdentity_6 hP
  have hz0Impl := P.aevalIffNeZero hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have hrestImpl : P.oneLeFinrank (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.aevalIff_4 ^ i) := by
    apply P.sumMembership hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := hcoefImpl (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ hz0Impl), hci.2, P.orderIdentity_3 hM hz0Impl, hz]
    omega
  have hcj := hcoefImpl (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.unfoldMapNeg hM hrestImpl
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ hz0Impl) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ hz0Impl), hcj.2, P.orderIdentity_3 hM hz0Impl, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem linearIndependentGtPow (hE : IntermediateFieldAdjoinCondition_13 k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem rEqFinsupp {ι : Type} (b : Module.Basis ι k k') {r : F'}
    (hr : r ∈ Algebra.adjoin k' (Set.range (algebraMap F F'))) :
    ∃ φ : ι →₀ F, r = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ := by
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F')
  have hrange : r ∈ Set.range f := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [f]⟩
    · intro c
      exact ⟨c ⊗ₜ 1, by simp [f]⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add f u v⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
  obtain ⟨x, rfl⟩ := hrange
  obtain ⟨φ, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨φ, ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp [f, Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm]

private theorem yEqFinsupp (hE : IntermediateFieldAdjoinCondition_13 k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := rEqFinsupp b hr
  obtain ⟨ψ, rfl⟩ := rEqFinsupp b hs
  exact ⟨φ, ψ, rfl⟩

private def subalgebraInProof_254 (P : PlaceImpl k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.hAlgebraMapMemR }

private theorem finsuppEqAlgebraMap {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem asIdealIdentity_9 [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k' F'] (hM : PlaceValuationIdentityCondition_2)
    (hC : PlaceValuationIdentityCondition_3) (hMem : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) (hE : IntermediateFieldAdjoinCondition_13 k F k' F')
    (P : PlaceImpl k F) : ∃ P' : PlaceImpl k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := linearIndependentGtPow (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (subalgebraInProof_254 P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have hkA : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have hz1Impl : P.valuationIdentity P.aevalIff_4 = 1 := P.evalIdentity_6 hP
  have hz0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hP
  have hLogLeR_2 : P.aevalIff_4 ∈ P.R := (hMem k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.aevalIff_4, hRA _ hLogLeR_2⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have honeImpl : algebraMap F F' P.aevalIff_4 * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : subalgebraInProof_254 P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.aevalIff_4 • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [finsuppEqAlgebraMap, b.linearCombination_repr, map_one, map_smul, ← honeImpl, hfx,
        Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i))
          (fun _ => zero_smul _ _), Algebra.smul_def, Finsupp.mul_sum, Finsupp.mul_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring
    have heq := hli hlc
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : b.repr 1 = 0 := Finsupp.ext h
      exact one_ne_zero ((b.repr.map_eq_zero_iff).mp this)
    have hzi := congrArg (fun ψ => ψ i) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, φ'] at hzi
    have hRangeMembership : ((φ i : subalgebraInProof_254 P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : subalgebraInProof_254 P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have hgeImpl := (hMem k F P _).mp hRangeMembership
      have h1 := hM k F P _ _ hz0Impl h0
      rw [hzi, hC k F P _ hi] at h1
      rcases hgeImpl with h | h
      · exact h0 h
      · omega
  obtain ⟨V, hstrictImpl, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hHstrictIdentity : ∀ y ∈ A, y ∈ V := fun y hy => hstrictImpl hy
  have hzV : algebraMap F F' P.aevalIff_4 ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have hAlgebraMapEqBy_19 : (algebraMap F F' P.aevalIff_4)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr hz0Impl)
    · exact h
  refine ⟨⟨V, fun c => hHstrictIdentity _ (hkA c), fun h => hAlgebraMapEqBy_19 (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => hHstrictIdentity _ (hRA g hg)⟩
  by_contra hMulBound_24
  have hProductMapApplyTmul : ¬ P.oneLeFinrank 0 g := fun h => hMulBound_24 ((hMem k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => hProductMapApplyTmul (Or.inl h)
  have hneg : P.valuationIdentity g < 0 := by
    by_contra h
    exact hProductMapApplyTmul (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.valuationIdentity g = -((m : ℤ) + 1) := ⟨(-P.valuationIdentity g - 1).toNat, by omega⟩
  have hu0 : g * P.aevalIff_4 ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ hz0Impl)
  have hu : P.valuationIdentity (g * P.aevalIff_4 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ hz0Impl), P.orderIdentity_3 hM hz0Impl, hm, hz1Impl]
    push_cast
    ring
  have hSpecEqFromSpec : (g * P.aevalIff_4 ^ (m + 1))⁻¹ ∈ P.R :=
    (hMem k F P _).mpr (Or.inr (by rw [P.orderIdentity hM hu0, hu]; norm_num))
  have hidImpl : (P.aevalIff_4)⁻¹ = g * P.aevalIff_4 ^ m * (g * P.aevalIff_4 ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply hAlgebraMapEqBy_19
  rw [← map_inv₀, hidImpl, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (hHstrictIdentity _ (hRA _ hLogLeR_2)) m)) (hHstrictIdentity _ (hRA _ hSpecEqFromSpec))



section HermiteCondition

variable [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k' F'] in
private theorem algebraMapIff_12 {P' : PlaceImpl k' F'} {P : PlaceImpl k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuationIdentityEqZero_30 (hM : PlaceValuationIdentityCondition_2) (hMem : PlaceCondition_3) {P' : PlaceImpl k' F'}
    {P : PlaceImpl k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.valuationIdentity u = 0) : P'.valuationIdentity (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (hMem k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (hMem k F P _).mpr (Or.inr (by rw [P.orderIdentity hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((hMem k' F' P' _).mp ((algebraMapIff_12 h).mpr hu1)).resolve_left hu'
  have h2 := ((hMem k' F' P' _).mp ((algebraMapIff_12 h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.orderIdentity hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuationIdentityIdentity_90 (hM : PlaceValuationIdentityCondition_2) (hMem : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) {P' : PlaceImpl k' F'}
    {P : PlaceImpl k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.valuationIdentity (algebraMap F F' f) = P'.valuationIdentity (algebraMap F F' P.aevalIff_4) * P.valuationIdentity f := by
  have hz := P.aevalIffNeZero hP
  have hz1Impl := P.evalIdentity_6 hP
  set m := P.valuationIdentity f
  have hu : f * P.aevalIff_4 ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.valuationIdentity (f * P.aevalIff_4 ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.valuationIdentityIdentity hM hz, hz1Impl]; ring
  have hfe : f = (f * P.aevalIff_4 ^ (-m)) * P.aevalIff_4 ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.aevalIff_4 ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    valuationIdentityEqZero_30 hM hMem h hu hu0, map_zpow₀, P'.valuationIdentityIdentity hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem oneLeValuationIdentity_4 (hM : PlaceValuationIdentityCondition_2) (hMem : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) {P' : PlaceImpl k' F'}
    {P : PlaceImpl k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.valuationIdentity (algebraMap F F' P.aevalIff_4) := by
  have hz := P.aevalIffNeZero hP
  have hz1Impl := P.evalIdentity_6 hP
  have hz' : algebraMap F F' P.aevalIff_4 ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.aevalIff_4 ∈ P.R := (hMem k F P _).mpr (Or.inr (by rw [hz1Impl]; norm_num))
  have h0 := ((hMem k' F' P' _).mp ((algebraMapIff_12 h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.valuationIdentity (algebraMap F F' P.aevalIff_4) = 0 := by omega
  have hinv : algebraMap F F' P.aevalIff_4⁻¹ ∈ P'.R := by
    refine (hMem k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.orderIdentity hM hz', he]; simp
  have := ((hMem k F P _).mp ((algebraMapIff_12 h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.orderIdentity hM hz, hz1Impl] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem algebraMapInProof_126 (hM : PlaceValuationIdentityCondition_2) (hMem : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) {P' : PlaceImpl k' F'}
    {P : PlaceImpl k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.oneLeFinrank 1 f) :
    P'.oneLeFinrank 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [valuationIdentityIdentity_90 hM hMem hP h h0]
  have := oneLeValuationIdentity_4 hM hMem hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem finsuppNeValuationIdentity (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hMem : PlaceCondition_3)
    (hP : PlaceValuationIdentityCondition_5) {P' : PlaceImpl k' F'} {P : PlaceImpl k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.oneLeFinrank 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.valuationIdentity (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.valuationIdentity (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => existsAlgebraMap_2 hM hA hC hP P (hφ i)
  set y := Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ
  set C : k' := ∑ i ∈ φ.support, a i • b i
  set D : F' := ∑ i ∈ φ.support, (φ i - algebraMap k F (a i)) • algebraMap k' F' (b i)
  have hy : y = algebraMap k' F' C + D := by
    simp only [y, C, D, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (a i) (b i), map_mul, ← IsScalarTower.algebraMap_apply k k' F',
      IsScalarTower.algebraMap_apply k F F', Algebra.smul_def, Algebra.smul_def, map_sub]
    ring
  have haj : a j ≠ 0 := by
    intro h0
    have := ha j
    rw [h0, map_zero, sub_zero] at this
    have := this.resolve_left hj
    omega
  have hC0Impl : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.oneLeFinrank 1 D := by
    refine P'.sumMembership hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.algebraMapInProof_3 hM (algebraMapInProof_126 hM hMem hP h (ha i)) (P'.algebraMapInProof_4 hC (b i))
  have hnot : ¬ P'.oneLeFinrank 1 y := by
    intro hy1
    have h2 : P'.oneLeFinrank 1 (algebraMap k' F' C) := by
      have := P'.subEqAddNeg hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact hC0Impl (P'.cEqZero_2 hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have hgeImpl : P'.oneLeFinrank 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.algebraMapInProof_4 hC C) (P'.leTransInProof (by norm_num) hD)
  have h1 := hgeImpl.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.valuationIdentity y := fun h' => hnot (Or.inr h')
  omega

private theorem valuationIdentityDistinct_13 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hMem : PlaceCondition_3)
    (hP : PlaceValuationIdentityCondition_5) {P' : PlaceImpl k' F'} {P : PlaceImpl k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.oneLeFinrank m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.valuationIdentity (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.valuationIdentity (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.valuationIdentity (algebraMap F F' P.aevalIff_4) * m := by
  have hNeInProof : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, hminImpl⟩ := φ.support.exists_min_image (fun i => P.valuationIdentity (φ i)) hNeInProof
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.valuationIdentity (φ j)
  have hgeImpl : ∀ i, P.oneLeFinrank m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (hminImpl i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.aevalIffNeZero hP
  have hz1Impl := P.evalIdentity_6 hP
  have hzmImpl : P.valuationIdentity (P.aevalIff_4 ^ (-m)) = -m := by rw [P.valuationIdentityIdentity hM hz, hz1Impl]; ring
  set ψ := (P.aevalIff_4 ^ (-m)) • φ
  have hψ : ∀ i, P.oneLeFinrank 0 (ψ i) := by
    intro i
    have := P.algebraMapInProof_3 hM (Or.inr hzmImpl.ge : P.oneLeFinrank (-m) (P.aevalIff_4 ^ (-m))) (hgeImpl i)
    simpa [ψ] using this
  have hMulEqPos : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have hValuationIdentityIdentity_41 : P.valuationIdentity (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, hzmImpl]; ring
  obtain ⟨hy0, hy⟩ := finsuppNeValuationIdentity b hM hA hC hMem hP h ψ hψ j hMulEqPos hValuationIdentityIdentity_41
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.aevalIff_4 ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have hzm' : P.aevalIff_4 ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, hgeImpl, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr hzm') hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr hzm') hy0, hy,
      valuationIdentityIdentity_90 hM hMem hP h hzm', P.valuationIdentityIdentity hM hz, hz1Impl]
    ring

omit [IrreducibleSubmoduleCondition k F] in
private theorem mEqN_16 {φ : ι →₀ F} {P : PlaceImpl k F} {m n : ℤ}
    (hm : (∀ i, P.oneLeFinrank m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.valuationIdentity (φ j) = m)
    (hn : (∀ i, P.oneLeFinrank n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.valuationIdentity (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem valuationIdentityEqOne_11 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hMem : PlaceCondition_3)
    (hP : PlaceValuationIdentityCondition_5) (hE : IntermediateFieldAdjoinCondition_13 k F k' F') {P' : PlaceImpl k' F'} {P : PlaceImpl k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.valuationIdentity (algebraMap F F' P.aevalIff_4) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := yEqFinsupp hE b t
  have ht0Impl : t ≠ 0 := by
    intro h0; rw [h0, PlaceImpl.valuationEqWithZero] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact ht0Impl hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact ht0Impl hφψ
  obtain ⟨m, -, -, h1, h1Impl⟩ := valuationIdentityDistinct_13 b hM hA hC hMem hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := valuationIdentityDistinct_13 b hM hA hC hMem hP h ψ hψ
  rw [hφψ, P'.valuationIdentityIdentity_2 hM h1 h2, h1Impl, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := oneLeValuationIdentity_4 hM hMem hP h; omega) ht

end HermiteCondition

private theorem valuationIdentityEqAsIdeal_2 [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k' F'] (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hMem : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) (hE : IntermediateFieldAdjoinCondition_13 k F k' F')
    (P' : PlaceImpl k' F') (P : PlaceImpl k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f := by
  by_cases hf : f = 0
  · simp [hf, PlaceImpl.valuationEqWithZero]
  rw [valuationIdentityIdentity_90 hM hMem hP h hf, valuationIdentityEqOne_11 hM hA hC hMem hP hE h, one_mul]

private theorem eq_of_comap_eq [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k' F'] (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hMem : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) (hE : IntermediateFieldAdjoinCondition_13 k F k' F')
    (P₁ P₂ : PlaceImpl k' F') (P : PlaceImpl k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply PlaceImpl.pEqQ
  ext y
  rw [hMem k' F' P₁ y, hMem k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, PlaceImpl.oneLeFinrank]
  obtain ⟨φ, ψ, hφψ⟩ := yEqFinsupp hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, hProductMapApplyTmul_3, hProductMapApplyTmul_6, hProductMapApplyTmul_7⟩ := valuationIdentityDistinct_13 b hM hA hC hMem hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', hProductMapApplyTmul_5, hProductMapApplyTmul_9⟩ := valuationIdentityDistinct_13 b hM hA hC hMem hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, hProductMapApplyTmul_2, -, hProductMapApplyTmul_4⟩ := valuationIdentityDistinct_13 b hM hA hC hMem hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, hProductMapApplyTmul_8⟩ := valuationIdentityDistinct_13 b hM hA hC hMem hP h₂ ψ hψ
  have hm := mEqN_16 ⟨hm₁, hProductMapApplyTmul_3⟩ ⟨hm₂, hProductMapApplyTmul_2⟩
  have hn := mEqN_16 ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.valuationIdentity y = m₁ - n₁ := by
    rw [hφψ, P₁.valuationIdentityIdentity_2 hM hProductMapApplyTmul_6 hProductMapApplyTmul_5, hProductMapApplyTmul_7, hProductMapApplyTmul_9, valuationIdentityEqOne_11 hM hA hC hMem hP hE h₁]; ring
  have o₂ : P₂.valuationIdentity y = m₂ - n₂ := by
    rw [hφψ, P₂.valuationIdentityIdentity_2 hM hProductMapApplyTmul_6 hProductMapApplyTmul_5, hProductMapApplyTmul_4, hProductMapApplyTmul_8, valuationIdentityEqOne_11 hM hA hC hMem hP hE h₂]; ring
  simp only [PlaceImpl.oneLeFinrank, hy, false_or, o₁, o₂, hm, hn]

end SumTmulBasisLeftEqZeroEqReprBasisTheory

theorem hFComap : PlaceConditionCondition_41 := by
  intro _ hM hA hC hMem hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (hMem k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : PlaceImpl k F :=
        { R := P'.R.comap (algebraMap F F')
          hAlgebraMapMemR := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.hAlgebraMapMemR _
          ne_top := htop }
      exact ⟨P, rfl, SumTmulBasisLeftEqZeroEqReprBasisTheory.valuationIdentityEqAsIdeal_2 hM hA hC hMem hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := SumTmulBasisLeftEqZeroEqReprBasisTheory.asIdealIdentity_9 hM hC hMem hP hE P
    exact ⟨P', hP', fun Q hQ => SumTmulBasisLeftEqZeroEqReprBasisTheory.eq_of_comap_eq hM hA hC hMem hP hE Q P' P hQ hP'⟩

end Arithmetic.FunctionFieldCurves
