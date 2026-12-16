module
public import P.FixedDegreeWittMethod.WittCoordinateIdeals.ElimCoeffDen

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.BlowupSubstitution Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Fintype (card)
open Arithmetic.V.GrowthSteps.PrimeCharPCondition_7

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def inrSuccPos {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : idealMvPowerSeries K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    idealMvPowerSeries K fun _ : LeadCarrier ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma depMembership_13 {ι : Type} {K : Type} [Field K] (v : elimInr fun _ : ι => m + 1)
    (hvImpl : v.1.2 = 0) (a : ℕ) :
    (X v : idealMvPowerSeries K fun _ : ι => m + 1) ^ a ∈ submoduleDep p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [depIffSupport]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : elimInr (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * natDegreeBound p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, hvImpl, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma prodMemSubmoduleDep_9 {ι κ : Type} {K : Type} [Field K] (v : κ → elimInr fun _ : ι => m + 1)
    (hvImpl : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : idealMvPowerSeries K fun _ : ι => m + 1) ^ b j) ∈
      submoduleDep p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [depIffSupport]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : idealMvPowerSeries K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [asIdealEqP]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mulMemDep (depMembership_13 (p := p) (K := K) (v j) (hvImpl j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma renameMemSubmoduleDep_3 {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : idealMvPowerSeries K fun _ : ι => m + 1} (hR : R ∈ submoduleDep p _ K 1 γ) :
    (rename (fun v : elimInr (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      elimInr fun _ : ζ => m + 1)) R : idealMvPowerSeries K fun _ : ζ => m + 1) ∈ submoduleDep p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := depIffSupport.1 hR
  refine depIffSupport.2 ?_
  have hinj : Function.Injective (fun v : elimInr (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      elimInr fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [asIdealEqP]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma submoduleDepCApply {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : idealMvPowerSeries K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ submoduleDep p _ K 1 γ) :
    inrSuccPos (m := m) c a b R₀ ∈ submoduleDep p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : idealMvPowerSeries K fun _ : LeadCarrier ι r' r => m + 1) ∈ submoduleDep p _ K 1 0 := by
    rw [depIffSupport]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [asIdealEqP]
  have h1 := mulMemDep (mulMemDep (mulMemDep hC (depMembership_13 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : elimInr fun _ : LeadCarrier ι r' r => m + 1) rfl a))
    (prodMemSubmoduleDep_9 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      elimInr fun _ : LeadCarrier ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (renameMemSubmoduleDep_3 (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma algebraMapInr {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : idealMvPowerSeries K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : Pt p (LeadCarrier ι r' r) S) :
    ev K _ z (inrSuccPos (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold inrSuccPos
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqCoeff z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqCoeff z _
  · exact aeval_rename _ _ _

private lemma depBound_11 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : idealMvPowerSeries K dep} (h : R ∈ submoduleDep p dep K ω γ) (hγ : γ ≤ γ') : R ∈ submoduleDep p dep K ω γ' := by
  rw [depIffSupport] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma algebraMapIdentity_37 {F : Type} [Field F] {artinLSeriesFilter b U E binaryPolynomialSubIff_2 n1 n2Impl toNNRealSubmodule X colIdentityMemValuationSubring BinaryPolynomialImpl subIff ConstAlgebraMapMemCondition submoduleInProof_31 : F}
    (hR : U * (submoduleInProof_31 * artinLSeriesFilter) = X * ConstAlgebraMapMemCondition) (hMp : submoduleInProof_31 * subIff = E * n2Impl) (hMulEqOne_5 : E * binaryPolynomialSubIff_2 = 1)
    (h12 : n1 * n2Impl = toNNRealSubmodule) (hP : colIdentityMemValuationSubring * BinaryPolynomialImpl = subIff) (hβ : b * toNNRealSubmodule * U = X * BinaryPolynomialImpl)
    (hNeInProof : U * E * n2Impl * BinaryPolynomialImpl ≠ 0) : artinLSeriesFilter = b * (binaryPolynomialSubIff_2 * n1 * colIdentityMemValuationSubring * ConstAlgebraMapMemCondition) := by
  apply mul_left_cancel₀ hNeInProof
  linear_combination (-(U * BinaryPolynomialImpl * artinLSeriesFilter)) * hMp + (BinaryPolynomialImpl * subIff) * hR -
    (U * n2Impl * n1 * colIdentityMemValuationSubring * BinaryPolynomialImpl * b * ConstAlgebraMapMemCondition) * hMulEqOne_5 - (U * b * ConstAlgebraMapMemCondition * colIdentityMemValuationSubring * BinaryPolynomialImpl) * h12 -
    (U * b * ConstAlgebraMapMemCondition * toNNRealSubmodule) * hP - (subIff * ConstAlgebraMapMemCondition) * hβ

end Section

private lemma sumIdentity_192 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hspanCharP : ArithmeticCondition_52 := by
  intro hInv hNO hTypeInProof_8 hIntegrableGtMul p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ hjacImpl hx hslImpl hν
    hspanImpl θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨hAevalGtElim, hSection_2, hQV, hLogLePow_11⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := shiftNeZero x Q hAevalGtElim
  have hT := elimCoeffNeZero hInv Q x A ν w hx hw hslImpl hspanImpl hP
  set T := natDegreeNeEval p m (elimCoeff_2 x ν) (zMemRange p m w (shift p m x Q)) with hTdef
  obtain ⟨I, hI, hIsMaximalEqIdeal_2⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => mapDomainEqDegree p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → elimCoeff_2 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, mapDomainEqDegree p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := supportLeSum _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold zMemRange at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := supportBound_5 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (hSection_2 c hc l))
  have hper : ∀ k : Fin r, mapDomainEqDegree p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' hNeInProof
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact hNeInProof (by simp [elimCoeff_2, hl]))
    simpa using this
  have coeffInProof_52 : ∑ i, mapDomainEqDegree p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (mvPolynomialWittVector p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have hAddIdentity_64 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w hQV
    (fun i j _ => by rw [hρ i]) hjacImpl htan hw I hI
  have hlowImpl : ∀ j : Fin r, l' * p ^ m ≤ mapDomainEqDegree p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => mapDomainEqDegree p I (.inr k))
      (Finset.mem_univ j)
    have hrestImpl : ∑ k ∈ Finset.univ.erase j, mapDomainEqDegree p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have hByIdentity_12 : asIdealEqP p 1 I ≤ θ := by
    rw [PrimeCharPCondition_7.depIdentity, div_le_iff₀ hpos]
    exact_mod_cast coeffInProof_52
  refine ⟨elimCoeffDen (p := p) (m := m) K σ r' r w Q I, cardShift D w Q hSection_2 I, ?_, ?_⟩
  · rw [elimInProof_42]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ sectionInProof he₀
  obtain ⟨R₀, hR₀, hPowEqPowMul_5⟩ := hIntegrableGtMul p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (hLogLePow_11 e ε N sectionInProof) hByIdentity_12
  refine ⟨inrSuccPos (m := m) ((e₀ : K)⁻¹ ^ (∑ i, mapDomainEqDegree p I i)) (θ * p ^ m - ∑ a, mapDomainEqDegree p I (.inl a))
    (fun j => mapDomainEqDegree p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine depBound_11 (submoduleDepCApply _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, mapDomainEqDegree p I (.inl a) + ∑ j, (mapDomainEqDegree p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (mapDomainEqDegree p I (.inr j) - l' * p ^ m) ≤ ∑ j, mapDomainEqDegree p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, mapDomainEqDegree p I (.inr j) ≤ ∑ i, mapDomainEqDegree p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, mapDomainEqDegree p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have hdivImpl : (((θ * p ^ m - ∑ a, mapDomainEqDegree p I (.inl a) +
        ∑ j, (mapDomainEqDegree p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at hdivImpl ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy gam_3 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', Pt.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have hsh : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := shiftEqAlgebraMap (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : HermiteCondition p m w (shift p m x' Q) := hsh ▸ subIdentity_7 _ hw
  have hwI := finsuppEqW (p := p) (m := m) (elimCoeff_2 x ν) w _ I hI
  have hR := hPowEqPowMul_5 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := gam_3
  choose indepCondition hAddIdentityIdentity using hA1
  choose bjImpl sectionInProof_2 cjImpl sectionInProof_4 hValuationDistinct_6 sectionInProof_3 using hA2
  set E : Ω' := (e₀ : Ω') with hBallIdentity_2
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * sectionInProof_2 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * cjImpl j i / π₀ (some j)) a) b
  let matrixInProof_20 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * indepCondition a' k) (fun j => E * bjImpl j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (elimCoeff_2 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * matrixInProof_20 k a := by
    funext l a
    have hCoeffEqAlgebraMap_2 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', Pt.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := hAddIdentityIdentity a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * indepCondition a k) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      simp only [Fintype.sum_sum_type, elimCoeff_2, M, matrixInProof_20, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := sectionInProof_3 j l
      simp only at h
      have hSection : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * bjImpl j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * sectionInProof_2 j a +
            Sum.elim (fun _ => 0) (cjImpl j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matrixInProof_20]
        simp only [sumIdentity_192]
        ring
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matrixInProof_20]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sumIdentity_192]
        ring
  have hlinImpl : natDegreeNeEval p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (zMemRange p m w (shift p m x' Q)) =
      natDegreeNeEval p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, hsh, ← coeffMapCoeffWeightedHomogeneousEq,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw hslImpl
        Ω' _ matrixInProof_20, hTdef, mvPolynomialIdentity_28, sumIdentity_25]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, hValuationDistinct_6 j i (by rw [Fin.lt_def]; omega)]
  have htriImpl := coeffIdentity_30 hTypeInProof_8 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => hIsMaximalEqIdeal_2 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [hlinImpl, htriImpl, MvPolynomial.coeff_map] at hR
  have filterInProof_54 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at filterInProof_54
  rw [elimInProof_42, algebraMapInr]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at filterInProof_54
  have hValueNeZero : ∀ o, π₀ o ≠ 0 := hπ
  have zMod_271 : ∑ a, mapDomainEqDegree p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ coeffInProof_52
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ mapDomainEqDegree p I i) * ∏ j, π₀ (some j) ^ mapDomainEqDegree p I (.inr j) =
      E ^ (∑ i, mapDomainEqDegree p I i) * π₀ none ^ (∑ a, mapDomainEqDegree p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ mapDomainEqDegree p I (.inr j) * π₀ (some j) ^ mapDomainEqDegree p I (.inr j) =
        E ^ mapDomainEqDegree p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, sectionInProof_4, mul_one]
      field_simp [hValueNeZero (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine algebraMapIdentity_37 hR hMp (E := E ^ (∑ i, mapDomainEqDegree p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, mapDomainEqDegree p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel zMod_271]) ?_ filterInProof_54 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (mapDomainEqDegree p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ mapDomainEqDegree p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (hlowImpl j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (hValueNeZero none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => hValueNeZero (some j)


end Arithmetic.V.GrowthSteps
