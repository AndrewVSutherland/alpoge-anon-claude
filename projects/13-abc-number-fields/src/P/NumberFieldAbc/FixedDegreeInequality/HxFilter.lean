import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem wittVectorIdentity_139 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem aevalIdentityEqElimInr {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (aevalIdentity p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : elimInr fun _ : ι => m + 1) := by
  simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem powerSeriesEqAeval {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem filterIdentity_25 {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (idealMvPowerSeries S fun _ : κ => m + 1) →ₐ[K] idealMvPowerSeries S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : Pt p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : Pt p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : MatrixCoeffCarrier K (m + 1) ι) :
    F (filterInProof_3 p m x ν Q) = filterInProof_3 p m x' ν' Q := by
  unfold filterInProof_3
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  simp only [Pt.map, map_add, map_sum, map_mul]
  congr 1
  · exact wittVectorIdentity_139 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact wittVectorIdentity_139 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact wittVectorIdentity_139 fun j hj => by
        rw [WittVector.map_coeff, aevalIdentityEqElimInr _ hj, aevalIdentityEqElimInr _ hj]; exact hX _

private theorem shiftEqAlgebraMap {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (idealMvPowerSeries S fun _ : ι => m + 1) →ₐ[K] idealMvPowerSeries S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : Pt p ι S} {x' : Pt p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : MatrixCoeffCarrier K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  simp only [Pt.map, Pi.add_apply, map_add]
  congr 1
  · exact wittVectorIdentity_139 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact wittVectorIdentity_139 fun j hj => by
      rw [WittVector.map_coeff, aevalIdentityEqElimInr _ hj, aevalIdentityEqElimInr _ hj]; exact hX _

private theorem mvPolynomialEqCoeff_2 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : MatrixCoeffCarrier K (m + 1) ι) (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := shiftEqAlgebraMap (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := aevalIdentity p _ K) (x' := x) (fun l j hj => by rw [aevalIdentityEqElimInr _ hj]; exact depEqCoeff (K := K) x _) Q
  rw [← h, pderivIdentity_2, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem sumEqFinsupp {ι : Type} [Fintype ι] [DecidableEq ι] (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ∑ l, mapDomainEqDegree p a l = Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem finsuppIdentity_4 {ι : Type} (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    asIdealEqP p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section PrimeSubfieldCondition
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def elimInr_53 (v : elimInr fun _ : ι × κ => m + 1) : elimInr fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def finsuppMapDomain_4 (b : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1) : ProjectiveVarietiesCondition fun _ : ι => m + 1 :=
  Finsupp.mapDomain elimInr_53 (b.filter fun v => v.1.1.2 = k)

private def submoduleSubfieldSubfield_4 (b : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1) : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem finsuppIdentity_74 (w : ℕ → ℕ) (b : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => w v.1.2) (finsuppMapDomain_4 k b) +
      Finsupp.weight (fun v : elimInr fun _ : ι × κ => m + 1 => w v.1.2) (submoduleSubfieldSubfield_4 k b) =
    Finsupp.weight (fun v : elimInr fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => w v.1.2) (finsuppMapDomain_4 k b) =
      Finsupp.weight (fun v : elimInr fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [finsuppMapDomain_4, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, submoduleSubfieldSubfield_4, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem finsuppIdentity_58 (v : elimInr fun _ : ι × κ => m + 1) (n : ℕ) :
    finsuppMapDomain_4 k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (elimInr_53 v) n else 0 := by
  split_ifs with h
  · rw [finsuppMapDomain_4, Finsupp.filter_single_of_pos
      (p := fun v : elimInr fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [finsuppMapDomain_4, Finsupp.filter_single_of_neg
      (p := fun v : elimInr fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem finsuppIdentity_77 (v : elimInr fun _ : ι × κ => m + 1) (n : ℕ) :
    submoduleSubfieldSubfield_4 k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : elimInr fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : elimInr fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem addIdentity_436 (b b' : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1) :
    finsuppMapDomain_4 k (b + b') = finsuppMapDomain_4 k b + finsuppMapDomain_4 k b' := by
  rw [finsuppMapDomain_4, finsuppMapDomain_4, finsuppMapDomain_4, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem addIdentity_543 (b b' : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1) :
    submoduleSubfieldSubfield_4 k (b + b') = submoduleSubfieldSubfield_4 k b + submoduleSubfieldSubfield_4 k b' :=
  Finsupp.filter_add

private theorem depEqSupport {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : Pt p (ι × κ) (idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : elimInr fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (elimInr_53 v) else C (X v))
    (b : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (finsuppMapDomain_4 k b) (monomial (submoduleSubfieldSubfield_4 k b) (algebraMap K S c)) := by
  have hprodImpl : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (finsuppMapDomain_4 k b) (monomial (submoduleSubfieldSubfield_4 k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, finsuppMapDomain_4, submoduleSubfieldSubfield_4, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b hvImpl hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, addIdentity_436, addIdentity_543,
        finsuppIdentity_58, finsuppIdentity_77]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [hprodImpl, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end PrimeSubfieldCondition

section IsOpenValuationConditionCondition
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem coeffIff_20 {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ submoduleMvPolynomial_8 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem mIdentity_8 (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (hNeInProof : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hNeInProof
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem existsPushNegCoeffSum {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ submoduleMvPolynomial_8 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [coeffIff_20]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end IsOpenValuationConditionCondition

section FilterCondition
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem finsuppLePow_3 {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : MatrixCoeffCarrier K (m + 1) ι} (hQ : Q ∈ submoduleDep p _ K 1 d) (x : Pt p ι S)
    {I : ProjectiveVarietiesCondition fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [mvPolynomialEqCoeff_2] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, htwImpl⟩ := addIdentity_12 (mem_support_iff.2 ha)
  have hdegImpl := depIffSupport.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [finsuppIdentity_4, div_le_iff₀ hp] at hdegImpl
  have h1 : Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sumEqFinsupp, ← sumEqFinsupp, htwImpl]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast hdegImpl
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem coeffEqElimInr {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (matrixWittVector_6 p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : elimInr fun _ : ι => m + 1) := by
  simp only [matrixWittVector_6, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact aevalIdentityEqElimInr l hj

private theorem filterIdentity_30 (Q : MatrixCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (filterInProof_3 p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((filterInProof_3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (idealMvPowerSeries S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then aevalIdentity p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((Pt.map (C : (idealMvPowerSeries S fun _ : ι × κ => m + 1) →+*
          idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [Pt.map, WittVector.map_coeff, mapAlgHom_apply, hφ, powerSeriesEqAeval]
  have onePoint_30 : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = aevalIdentity p _ S l := by simp [hν₁]
      rw [coeffEqElimInr _ _ l hj, e, aevalIdentityEqElimInr _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [matrixWittVector_6, matrixWittVector_5, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        aevalIdentityEqElimInr _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact depEqCoeff (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := filterIdentity_25 (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 onePoint_30 Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((Pt.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [Pt.map, WittVector.map_coeff, hψ, powerSeriesEqAeval]
  have onePoint_34 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, aevalIdentityEqElimInr _ hj, AlgHom.coe_restrictScalars', hψ]
      exact depEqCoeff (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, powerSeriesEqAeval]
  have h2 := filterIdentity_25 (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 onePoint_34 Q
  have e1 : ((filterInProof_3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ))
      Q).coeff I).map φ.toRingHom = (filterInProof_3 p m (Pt.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((filterInProof_3 p m (Pt.map C x) ν₁ Q).coeff I) = (filterInProof_3 p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end FilterCondition

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem finsuppIdentity_82 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : ProjectiveVarietiesCondition fun _ : ι × κ => m + 1} {I' : ProjectiveVarietiesCondition fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, mapDomainEqDegree p b (i, k) = mapDomainEqDegree p I' i) :
    Finsupp.weight (fun v : elimInr fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sumEqFinsupp, ← sumEqFinsupp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem hxFilter : PrimeCharPCondition_59 := by
  intro locInProof_62 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ finrankLog_3 hI
  classical
  set x' : Pt p ι (idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    Pt.map C (Pt.map C x) with hx'
  refine ⟨(filterInProof_3 p m x' (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ)) Q).coeff I,
    fun ν => filterIdentity_30 Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (idealMvPowerSeries S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        aevalIdentity p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', Pt.map, WittVector.map_coeff, hf, powerSeriesEqAeval]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ) l k').coeff j) =
          (matrixWittVector_6 p m b k (matrixWittVector_5 p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [coeffEqElimInr _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [matrixWittVector_6]
      · simp [matrixWittVector_6, h, WittVector.map_coeff, hf, powerSeriesEqAeval]
    have h := filterIdentity_25 (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, hMapAlgHomApply⟩ := locInProof_62 p m Γ K ι κ hΓ
  have hsum : (filterInProof_3 p m x' (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (finsuppMapDomain_4 k b) (monomial (submoduleSubfieldSubfield_4 k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have hsh : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := shiftEqAlgebraMap (mapAlgHom (IsScalarTower.toAlgHom K S
          (idealMvPowerSeries (idealMvPowerSeries S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', Pt.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : elimInr fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (elimInr_53 v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, coeffEqElimInr _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [matrixWittVector_6, h, ↓reduceIte, matrixWittVector_5, WittVector.map_coeff, aevalIdentityEqElimInr _ v.2]
        rfl
    rw [(hMapAlgHomApply _ (matrixWittVector_6 p m 0 k (matrixWittVector_5 p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [hsh I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [depEqSupport k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β hNeInProof => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := existsPushNegCoeffSum 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (finrankLog_3 I' (not_le.1 hlt))
    obtain ⟨mulLeAdd, -, hHjIdentity⟩ := hM I' I b hb
    have h1 := finsuppIdentity_74 k (fun j => j * p ^ j) b
    have h2 := finsuppIdentity_74 k (fun j => p ^ j) b
    have h3 := finsuppIdentity_82 mulLeAdd
    have h4 := finsuppLePow_3 hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at hNeInProof
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := mIdentity_8 _ _ _ _ _ hNeInProof
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨mulLeAdd, -, -⟩ := hM I' I b hb
    have h2 := finsuppIdentity_74 k (fun j => p ^ j) b
    have h3 := finsuppIdentity_82 mulLeAdd
    have h4 := finsuppLePow_3 hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [finsuppIdentity_4, finsuppIdentity_4, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end Arithmetic.FixedDegree
