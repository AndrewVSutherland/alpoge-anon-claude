module

public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
open ExportDependsOnTheory

variable {Γ Δ Θ : Type}

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := ExportDependsOnTheory.valueNonneg_6 A
theorem oneBound_8 (A : MixedSampleSpace → Prop) : eventProbability A ≤ 1 := ExportDependsOnTheory.oneBound_8 A
theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun ω => h ω
theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B := ExportDependsOnTheory.propextSubmoduleEq h
theorem valueEqZero_28 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬A ω) : eventProbability A = 0 := valueEqZero_26 h
theorem oneIdentity_55 : eventProbability (fun _ => True) = 1 := oneIdentity_10 fun _ => trivial
theorem submoduleInlLe {A B : MixedSampleSpace → Prop} {τ : ℝ} (hB : eventProbability (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    eventProbability (fun ω => ¬A ω) ≤ τ :=
  (measureRealMonoSubmoduleLe fun ω hA hB => hA (h ω hB)).trans hB
theorem addBound_5 {A B C : MixedSampleSpace → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : eventProbability A ≤ eventProbability B + eventProbability C :=
  (measureRealMonoSubmoduleLe (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem addDistinct_2 (Z Z' : MixedSampleSpace → Γ) (P : Γ → Prop) :
    eventProbability (fun ω => P (Z ω)) ≤ eventProbability (fun ω => P (Z' ω)) + eventProbability fun ω => Z ω ≠ Z' ω :=
  addBound_5 fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem addDistinctNeComm (Z Z' : MixedSampleSpace → Γ) (P : Γ → Prop) :
    |eventProbability (fun ω => P (Z ω)) - eventProbability fun ω => P (Z' ω)| ≤ eventProbability fun ω => Z ω ≠ Z' ω := by
  have h₁ := addDistinct_2 Z Z' P
  have h₂ := addDistinct_2 Z' Z P
  rw [propextSubmoduleEq (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem locGt {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.evalEqZero h').comp fun c => f c.1 c.2
theorem locGtC (c : Γ) : Loc fun _ : MixedSampleSpace => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurableSetInProof_2 {A : MixedSampleSpace → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  ExportDependsOnTheory.measurableSetInProof_2 h
theorem addIdentity_311 (A : MixedSampleSpace → Prop) {B : MixedSampleSpace → Prop} (hB : Loc B) :
    eventProbability A = eventProbability (fun ω => A ω ∧ B ω) + eventProbability fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurableSetInProof_2 hB)).symm
theorem sumIdentity_43 {A : MixedSampleSpace → Prop} {W : MixedSampleSpace → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : eventProbability A = ∑ w ∈ s, eventProbability fun ω => A ω ∧ W ω = w :=
  (sumIdentity_27 hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => propextSubmoduleEq fun _ => and_comm)
theorem polynomialNeNum {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ DependsOn Z' (I : Set MixedAlphabetIndex) :=
  existsDependsOn h h'

theorem indepGt {Z : MixedSampleSpace → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, locGtC (), fun c z => ?_⟩
  rw [oneIdentity_10 (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact propextSubmoduleEq fun _ => and_iff_left (Subsingleton.elim _ _)
theorem indepInProof_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z) :
    Indep Y Z' := h.mono hY (submoduleInjectiveSubmodule Z')
theorem indepInProof_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z') :
    Indep Z Y := h.mono (submoduleInjectiveSubmodule Z) hY
theorem mulIdentity_206 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    eventProbability (fun ω => P (Z ω) ∧ Z' ω = z) = eventProbability (fun ω => P (Z ω)) * eventProbability fun ω => Z' ω = z :=
  mulIdentity_56 h P (· = z)
theorem sumIdentityLocGtGt [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : eventProbability (fun ω => P (Z ω) (E ω)) = 𝔼 c, eventProbability fun ω => P (Z ω) c := by
  rw [sumIdentity_43 (locGt h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [propextSubmoduleEq (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], mulIdentity_206 h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem indepGtExpectCongrGt [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (P : Γ → Prop) :
    eventProbability (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [sumIdentityLocGtGt hE (indepGt hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [oneIdentity_10 fun _ => hc, valueEqZero_26 fun _ => hc]
open Classical in
theorem cardBound_36 [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    eventProbability (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := separableEqEval h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [sumIdentityLocGtGt hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (filterIdentity_3 h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * eventProbability fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, iccEqW h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (valueNonneg_6 _)

open Classical in
private theorem subIdentity_291 {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => f x ≠ f' (e x)) =
        ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => (k x, f' x) ∈ A) - ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjointSpan : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← unfoldCardCongrGt e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint disjointSpan).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem existsHIHV {Z : MixedSampleSpace → Δ} {V V' : MixedSampleSpace → Γ} (hZImpl : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), eventProbability (fun ω => (Z ω, V ω) ∈ A) - eventProbability (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : mixedRenamingGroup, moveVar k Z = Z ∧ eventProbability (fun ω => moveVar k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := hZImpl.evalEqZero (hV.evalEqZero hV')
  have derivationInProof_3 : DependsOn Z (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.fst (hI e)
  have mvPolynomialInProof_44 : DependsOn V (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg (·.2.1) (hI e)
  have hDependsOnIdentity_20 : DependsOn V' (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := subIdentity_291 (fun x => Z (extendByZero I x)) (fun x => V' (extendByZero I x))
    fun x => V (extendByZero I x)
  obtain ⟨g, hg, act⟩ := moveIdentity_8 I e
  let k : mixedRenamingGroup := ⟨g, I, hg⟩
  have tg : ∀ ω, submoduleSize I (g ω) = e (submoduleSize I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← submoduleSizeIdentity derivationInProof_3 (g ω), tg, ke, submoduleSizeIdentity derivationInProof_3]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set MixedAlphabetIndex) := fun ω ω' eq => by
    have : submoduleSize I ω = submoduleSize I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [hDependsOnIdentity_20 eq, ← submoduleSizeIdentity mvPolynomialInProof_44 (g ω), ← submoduleSizeIdentity mvPolynomialInProof_44 (g ω'), tg, tg, this]
  have dA : ∀ W : MixedSampleSpace → Γ, DependsOn W (I : Set MixedAlphabetIndex) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set MixedAlphabetIndex) :=
    fun W weierstrassCurve_3 _ _ e => congrArg (· ∈ A) (Prod.ext (derivationInProof_3 e) (weierstrassCurve_3 e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => moveVar k V' ω ≠ V ω) = moveVar k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, locIdentity_2 k ⟨I, dep⟩, submoduleSizeUnivEq dep, submoduleSizeUnivEq (dA V mvPolynomialInProof_44), submoduleSizeUnivEq (dA V' hDependsOnIdentity_20), sizeInProof_3,
    sizeInProof_3, sizeInProof_3, ← he]
  exact congrArg ContinuousDifferentiableCondition.degreeOfEqMinpoly (funext fun x => by rw [← submoduleSizeIdentity mvPolynomialInProof_44 (g _), tg, submoduleSizeEqX])
theorem disjointIdentity [Fintype Γ] [Nonempty Γ] {Z : MixedSampleSpace → Δ} {V : MixedSampleSpace → Γ} (hZImpl : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      eventProbability (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, eventProbability fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := isRatLeSqrt Γ hZImpl
  obtain ⟨k, hk, hτ⟩ := existsHIHV hZImpl hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [sumIdentityLocGtGt u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨moveVar k E₀, u₀.locInProof k, hk ▸ i₀.locInProof k, hτ⟩
theorem indepDistinct [Fintype Γ] [Nonempty Γ] {L L' : MixedSampleSpace → Δ} {V E : MixedSampleSpace → Γ} (hL : Loc L)
    (hV : Loc V) (hE : IsUniformLocal E) (hi : Indep E L') : ∃ E' : MixedSampleSpace → Γ, IsUniformLocal E' ∧ Indep E' L ∧
      eventProbability (fun ω => E' ω ≠ V ω) ≤ eventProbability (fun ω => E ω ≠ V ω) + 2 * eventProbability fun ω => L ω ≠ L' ω := by
  refine disjointIdentity hL hV fun A => ?_
  have h₁ := addDistinct_2 (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := addBound_5 (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : eventProbability (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, eventProbability fun ω => (L ω, c) ∈ A) + eventProbability fun ω => L ω ≠ L' ω := by
    rw [sumIdentityLocGtGt hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (eventProbability fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (addDistinct_2 L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [propextSubmoduleEq (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem disjointBound [Fintype Γ] {Z : MixedSampleSpace → Δ} {V E₀ : MixedSampleSpace → Γ} (hV : Loc V) (h₀ : IsUniformLocal E₀)
    (hi : Indep E₀ Z) (I : Finset MixedAlphabetIndex) :
    ∃ (E : MixedSampleSpace → Γ) (U : Finset MixedAlphabetIndex), Disjoint I U ∧ IsUniformLocal E ∧ Indep E Z ∧
      eventProbability (fun ω => E ω ≠ V ω) ≤ eventProbability (fun ω => E₀ ω ≠ V ω) ∧ IsDeterminedBy E (pairVariables (pairVariables Z V) (submoduleSize U)) := by
  have hP : Loc (pairVariables Z V) := hi.2.1.evalEqZero hV
  obtain ⟨K, hK⟩ := id hP
  have cond : ConditionallyIndependent (pairVariables Z V) E₀ (pairVariables Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact propextSubmoduleEq fun _ => by tauto
    · rw [valueEqZero_28 (A := fun ω => pairVariables Z V ω = c ∧ E₀ ω = z ∧ pairVariables Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        valueEqZero_28 (A := fun ω => pairVariables Z V ω = c ∧ pairVariables Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.algebraicNumbersEqConj (submoduleInjectiveSubmodule _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have hValueEqZero_21 : moveVar g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : moveVar g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨moveVar g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.locInProof g,
    hValueEqZero_21 ▸ hi.locInProof g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact locIdentity_2 g (locGt h₀.1 hV (· ≠ ·))

end ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
