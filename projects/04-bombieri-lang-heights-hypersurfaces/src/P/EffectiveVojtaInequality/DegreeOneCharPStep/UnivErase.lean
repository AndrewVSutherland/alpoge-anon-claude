module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DataAt
public import P.EffectiveVojtaInequality.DegreeOneTransfer.HkCastNonneg
public import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer Arithmetic.WittVectorMethod.IntegerPointTransfer

namespace PrimeCharPCondition_167

section grpOverPrimes_2
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem aevalIdentityEqSuccPos (m : ℕ) (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1) := by
  simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem depInProof_48 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natDegreeBound (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem grpOverMemSubmoduleDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWeightTheory.bMemMonomial
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => grpOverEqSuccPos m l) hb
  have hw : asIdealEqP (dep := fun _ : ι => m + 1) p τ (FinsuppWeightTheory.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWeightTheory.finsuppIdentity_9 (fun l => depInProof_48 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem depMembership_4 (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K (X l) ∈ submoduleDep p _ K ω t₀ := by
  have h := grpOverMemSubmoduleDep_2 (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact depBound_5 hl h
end grpOverPrimes_2

section submoduleInProof_82
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prodMemDep {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → idealMvPowerSeries K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (b i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_2 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submoduleBound_10 {M : Submodule K (idealMvPowerSeries K dep)} {y : idealMvPowerSeries K dep} {s t : ℝ} (hy : y ∈ M * submoduleDep p dep K 1 s) :
    Submodule.span K {y} * submoduleDep p dep K 1 t ≤ M * submoduleDep p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mulMemDep_2 hy hb)

theorem yMemSubmoduleDep {A I S : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * submoduleDep p dep K 1 k) (hx : x ∈ (S ⊔ I) * submoduleDep p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * submoduleDep p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * submoduleDep p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (depBound_5 (by exact_mod_cast (by omega : k ≤ k')))
  · refine (submoduleBound_10 hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (depBound_5 ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem coeffEqZero_73 {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (depIffSupport.1 hQ) 0 (mem_support_iff.2 h)
  rw [asIdealEqP, map_zero] at h'
  linarith

theorem pEqZero_56 [IsEmpty (elimInr dep)] {ω : ι → ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ submoduleDep_3 p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (depIffSupport_3.1 hP) 0 (mem_support_iff.2 h)
    rw [asIdealEqP, map_zero] at h'
    linarith
end submoduleInProof_82

section sums

theorem sumLeRange_5 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end sums


section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittVector_98 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_39 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittVector_98 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem wittVectorEqGrpOver_3 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittVector_98 (idealMvPowerSeries K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) P) =
      grpOver p (fun _ : ι => m + 1) K (rename y (map (wittVector_98 K m) P)) := by
  have h : (wittVector_98 (idealMvPowerSeries K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => aevalIdentity p (fun _ : ι => m + 1) K (y l)) =
      (grpOver p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittVector_98 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, wittVectorEqCoeff_39, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, grpOver, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', wittVectorEqCoeff_39, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, grpOver, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem algebraMapLeTotalDegree {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section forms
variable {K σ μ : Type} [Field K]

theorem fEqCoeff_7 [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (hmonImpl : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => hmonImpl h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end forms

def coeffMon_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • grpOver p _ K (X ((.inr (.inr (.inr (b, j, false))) : ArithmeticCarrier_2 α β μ), i))

def univErase_18 {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : MatrixCoeffCarrier K n ι) (h ℓ w : Fin d → MatrixCoeffCarrier K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : MatrixCoeffCarrier K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem univEraseMemSubmoduleDep {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : MatrixCoeffCarrier K n ι) (h ℓ w : Fin d → MatrixCoeffCarrier K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch submoduleDep_18 padicIntDistinct : ℝ} (hg : g ∈ submoduleDep p _ K ω cg) (hh : ∀ i, h i ∈ submoduleDep p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ submoduleDep p _ K ω submoduleDep_18) (hw : ∀ i, w i ∈ submoduleDep p _ K ω padicIntDistinct) :
    univErase_18 g h ℓ w a G j ∈ submoduleDep p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * submoduleDep_18 + G i * (d - 1) * padicIntDistinct) else a * ch) := by
  unfold univErase_18
  refine mulMemDep hg (prodMemDep _ _ _ fun i _ => ?_)
  split_ifs
  · refine mulMemDep ?_ ?_
    · have h1 := powMemDep (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := prodMemDep (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * padicIntDistinct)
        fun i' _ => powMemDep (hw i') (G i)
      refine depBound_5 (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact powMemDep (hh i) a
end degrees

section existsMatrixDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem submoduleDepMembership (ω : ArithmeticCarrier_2 α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : grpOverInr (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ submoduleDep p _ K ω t₀ :=
  depMembership_4 m ω _ (hω _).1 (hω _).2

theorem denSubmoduleDep_7 [CharP K p] (ω : ArithmeticCarrier_2 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i ∈ submoduleDep p _ K ω (t₀ * N) := by
  have h := wittVectorEqGrpOver_3 (K := K) m (fun l => (((.inl (.inl l)) : ArithmeticCarrier_2 α β μ), i)) (den i)
  rw [wittVectorEqCoeff_39] at h
  rw [evalWittVector_5, Nat.add_sub_cancel, h]
  refine depBound_5 (mul_le_mul_of_nonneg_left ?_ ht) (grpOverMemSubmoduleDep_2 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((algebraMapLeTotalDegree _ _).trans (hN i))

theorem denInProof_9 [CharP K p] (ω : ArithmeticCarrier_2 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    denInProof_3 (β := β) (μ := μ) p K (m + 1) den E ∈ submoduleDep p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := prodMemDep Finset.univ
    (fun i => (grpOverInr (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * evalWittVector_5 (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => powMemDep (mulMemDep (submoduleDepMembership ω hω 1 i) (denSubmoduleDep_7 ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem submoduleDepUnfold (ω : ArithmeticCarrier_2 α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    grpOverRename (β := β) (μ := μ) p K (m + 1) e f i ∈ submoduleDep p _ K ω (t₀ * κ) := by
  unfold grpOverRename
  refine depBound_5 (mul_le_mul_of_nonneg_left ?_ ht) (grpOverMemSubmoduleDep_2 m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem grpOverMemSubmoduleDep_25 [Fintype μ] (ω : ArithmeticCarrier_2 α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → ArithmeticCarrier_2 α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (y j, i)) ∈ submoduleDep p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (depMembership_4 m ω _ (h j).1 (h j).2)

theorem coeffMon_2 [CharP K p] (grpOverPrimes_2 : PrimeCharPCondition_131) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (hmonImpl : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    coeffMon (α := α) (β := β) p K (m + 1) mon f b i -
        (grpOver p _ K (X ((.inr (.inr (.inl b)) : ArithmeticCarrier_2 α β μ), i)) * grpOverRename (β := β) (μ := μ) p K (m + 1) e f i +
          grpOverInr (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * coeffMon_3 p K (m + 1) mon f b i) ∈
      submoduleInProof_15 p K (m + 1) k (evalWittVector_6 p K (m + 1) den num e u a E mon) := by
  have hrel := (grpOverPrimes_2 p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have hform : grpOverRename (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • grpOverRename (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [fEqCoeff_7 mon hmonImpl hsurj hf]
    simp only [grpOverRename, map_sum, map_smul]
  rw [hform]
  simp only [coeffMon, coeffMon_3, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end existsMatrixDiagonal

section filterInProof_2
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem nullLeSubmoduleDep {ι κ φ : Type} {k : ℕ} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ submoduleDep p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem monInProof_2 (G : ℕ → ℕ) (j : ℕ) :
    surjectiveIffValuation (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, grpOverInr (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [surjectiveIffValuation, grpOverInr]

variable [Fact p.Prime]

theorem submoduleDen_2 [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : ArithmeticCarrier_2 α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : MatrixCoeffCarrier K n (ArithmeticCarrier_2 α β μ × Fin d)}
    (h1 : y ∈ submoduleDep p _ K 1 k') (h2 : y ∈ submoduleDep p _ K (fun q : ArithmeticCarrier_2 α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {surjectiveIffValuation (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      submoduleInProof_15 p K n k' (evalWittVector_6 p K n den num e u a E mon) ⊔ dataAt p K n k' den num e u a E mon τ γ G (j + 1)) *
        submoduleDep p _ K 1 k') :
    y ∈ dataAt p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold dataAt
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end filterInProof_2

end PrimeCharPCondition_167

open PrimeCharPCondition_167 in
theorem hkDen_2 : ArithmeticVariantsCondition_70 := by
  intro algebraicIndependentGtIdeal grpOverPrimes_2 d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := algebraicIndependentGtIdeal d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden hmonImpl hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : denCoeffMon (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [denCoeffMon, denInProof_3]
    have e1 : denInProof_3 (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [denInProof_3]
    rw [e0]
    by_cases hValueNonneg_24 : 0 ≤ γ 0
    · unfold dataAt
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨depMembership_2 (Nat.cast_nonneg _), depMembership_2 hValueNonneg_24⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : surjectiveIffValuation (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [surjectiveIffValuation]
      rw [hp]
      exact xMemDep_2 (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ dataAt p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (elimInr fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [pEqZero_56 (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact coeffEqZero_73 (lt_of_not_ge hValueNonneg_24) (nullLeSubmoduleDep _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have hk1Impl : 1 ≤ k' := by omega
    have honeImpl : ∀ q : ArithmeticCarrier_2 α β μ × Fin d,
        0 ≤ (1 : ArithmeticCarrier_2 α β μ × Fin d → ℝ) q ∧ (1 : ArithmeticCarrier_2 α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have hone' : ∀ q : ArithmeticCarrier_2 α β μ × Fin d, 0 ≤ (1 : ArithmeticCarrier_2 α β μ × Fin d → ℝ) q ∧
        (1 : ArithmeticCarrier_2 α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(honeImpl q).1, (honeImpl q).2.trans hc⟩
    let g := denInProof_3 (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d) :=
      fun i => grpOverRename (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d) :=
      fun i => coeffMon (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d) :=
      fun i => grpOver p _ K (X ((.inr (.inr (.inl (b i))) : ArithmeticCarrier_2 α β μ), i))
    let wbImpl : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d) :=
      fun i => grpOverInr (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → MatrixCoeffCarrier K (m + 1) (ArithmeticCarrier_2 α β μ × Fin d) :=
      fun i => coeffMon_3 p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ submoduleDep p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine depBound_5 ?_ (denInProof_9 1 zero_le_one honeImpl den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have hstepImpl : ∀ j : Fin d, univErase_18 g hb ℓ wbImpl a' G (j + 1) ∈ submoduleDep p _ K 1 k ∧
        univErase_18 g hb ℓ wbImpl a' G (j + 1) ∈ (Submodule.span K {(∏ i, wbImpl i) ^ G j} ⊔
          submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {univErase_18 g hb ℓ wbImpl a' G j}) * submoduleDep p _ K 1 k :=
      hk p K _ (m + 1) (submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon)) g hb ℓ tb wbImpl vb hg
        fun i => ⟨depBound_5 (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (submoduleDepUnfold 1 zero_le_one (fun q => (honeImpl q).2) e (hhom i) i),
          grpOverMemSubmoduleDep_25 1 _ _ i fun _ => hone' _,
          depMembership_4 m 1 _ (hone' _).1 (hone' _).2,
          submoduleDepMembership 1 hone' 3 i,
          grpOverMemSubmoduleDep_25 1 _ _ i fun _ => hone' _,
          coeffMon_2 grpOverPrimes_2 hk1Impl den num e u mon hmonImpl hsurj (hhom i) (b i) i⟩
    have hXMemBound : ∀ j, j < d → univErase_18 g hb ℓ wbImpl a' G j ∈
        (dataAt p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          submoduleInProof_15 p K (m + 1) k' (evalWittVector_6 p K (m + 1) den num e u a E mon)) * submoduleDep p _ K 1 c₁ →
        univErase_18 g hb ℓ wbImpl a' G (j + 1) ∈ dataAt p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := hstepImpl ⟨j, hj⟩
      refine submoduleDen_2 (depBound_5 (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := univEraseMemSubmoduleDep (fun q : ArithmeticCarrier_2 α β μ × Fin d => τ q.1) g hb ℓ wbImpl a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (submoduleDep_18 := s) (padicIntDistinct := τ (.inr (.inl 3)))
          (denInProof_9 _ ht (fun q => hτ q.1) den hden E)
          (fun i => submoduleDepUnfold _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => grpOverMemSubmoduleDep_25 _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => depMembership_4 m _ _ (hτ _).1 le_rfl)
        refine depBound_5 ?_ hF
        have hsum := sumLeRange_5 (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have hDetIdentity_8 := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [monInProof_2]
        exact yMemSubmoduleDep (by omega) h2 hx
    have hallImpl : ∀ j, j < d → univErase_18 g hb ℓ wbImpl a' G (j + 1) ∈
        dataAt p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine hXMemBound 0 hj ?_
        have e0 : univErase_18 g hb ℓ wbImpl a' G 0 = g * ∏ i, hb i ^ a' := by simp [univErase_18]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact hXMemBound (j + 1) hj (xMemDep_2 (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : univErase_18 g hb ℓ wbImpl a' G d = denCoeffMon (β := β) p K (m + 1) den mon h a' E G b := by
      unfold univErase_18 denCoeffMon
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := hallImpl (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
