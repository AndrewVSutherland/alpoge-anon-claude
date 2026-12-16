import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairCardEmptyTheory

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

def submoduleInProof_418 (hL : CardInjectiveSupportMonomialPrimes) (G : Finset (PlaceImpl k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.oneLeFinrank 0 f}
  add_mem' {a b} ha hb P hP := hL.addValuationWithTop k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.algebraMapInProof_3 hL.unfoldVAdd (P.algebraMapInProof_4 hL.ratFunc c) (hf P hP)

theorem powLeSubmodule_4 (hL : CardInjectiveSupportMonomialPrimes) {G : Finset (PlaceImpl k F)} {U : Submodule k F}
    (h : U ≤ submoduleInProof_418 hL G) : ∀ n : ℕ, U ^ n ≤ submoduleInProof_418 hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.algebraMapInProof_4 hL.ratFunc (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.algebraMapInProof_3 hL.unfoldVAdd (powLeSubmodule_4 hL h n ha P hP) (h hb P hP)

def derivationInProof_24 (hL : CardInjectiveSupportMonomialPrimes) {G : Finset (PlaceImpl k F)} (M : Submodule k F) (hM : M ≤ submoduleInProof_418 hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.addNePadicValRat hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.algebraMapInProof_2 hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2
      (P.1.algebraMapInProof_4 hL.ratFunc c) (hM f.2 P.1 P.2),
      P.1.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2]

theorem prodIdentity_4 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.oneLeFinrank 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.oneLeFinrank 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (1 : k)
    · simpa using P.algebraMapInProof_4 hL.ratFunc (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.algebraMapInProof_2 hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 h3 h2, h1]
    exact ⟨rfl, by simpa using P.algebraMapInProof_3 hL.unfoldVAdd h3 h2⟩

theorem placeCondition_6 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) {P : PlaceImpl k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.oneLeFinrank 0 f := by
  have h := (hL.placeCondition k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def finsuppSingle_42 (S : Finset (PlaceImpl k F)) : EqnLocallyOpensToBaseData k F := ∑ P ∈ S, Finsupp.single P 1

omit [IrreducibleSubmoduleCondition k F] in
open Classical in
theorem finsuppSingleIdentity_10 (S : Finset (PlaceImpl k F)) (P : PlaceImpl k F) :
    finsuppSingle_42 S P = if P ∈ S then 1 else 0 := by
  unfold finsuppSingle_42
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem finsuppSingleEqCard_2 (S : Finset (PlaceImpl k F)) : (finsuppSingle_42 S).asIdealEqP = S.card := by
  classical
  unfold finsuppSingle_42
  induction S using Finset.induction_on with
  | empty => simp [EqnLocallyOpensToBaseData.asIdealEqP]
  | insert a s ha ih =>
    have h1 : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single a (1 : ℤ) : EqnLocallyOpensToBaseData k F) = 1 := by
      unfold EqnLocallyOpensToBaseData.asIdealEqP
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, EqnLocallyOpensToBaseData.mLeAdd, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem finsuppSingleIff_2 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) {S : Finset (PlaceImpl k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = pImpl k ((2 : ℤ) • X.K + 0) from rfl, hL.placeCondition k F]
    simp
  rw [hR, hL.placeCondition k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    finsuppSingleIdentity_10]
  constructor
  · intro h
    refine ⟨fun P => P.leTransInProof ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2
      rw [map_zero, sub_zero]
      exact P.leTransInProof (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.algebraMapInProof_8 hL.ratFunc_2 (P.leTransInProof (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.leTransInProof (by norm_num) h1
    · simpa [hP] using h P

theorem finrankEqGenus_9 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (S : Finset (PlaceImpl k F))
    (hS : S.card + 2 < 2 * genusImpl k F) :
    (finrank k (pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 S)) : ℤ) = 3 * genusImpl k F - 3 - S.card := by
  have hdegImpl : ((2 : ℤ) • X.K - finsuppSingle_42 S).asIdealEqP = 2 * (2 * genusImpl k F - 2) - S.card := by
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hL.ratFunc_7 k F X, finsuppSingleEqCard_2]
  rw [hL.ratFunc_10 k F _ (by rw [hdegImpl]; omega), hdegImpl]
  ring

open Classical in
theorem cardIdentity_124 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * genusImpl k F ≤ finrank k U + c + 3)
    (B G : Finset (PlaceImpl k F)) (hbasisApply : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * genusImpl k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have depInProof_135 : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 ∅) := by
    simp [Frame.R, finsuppSingle_42]
  have : FiniteDimensional k (X.R 2 0) := hL.ratFunc_5 k F _
  have : FiniteDimensional k (pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 B)) := hL.ratFunc_5 k F _
  have : FiniteDimensional k (pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 (B ∪ G))) := hL.ratFunc_5 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hLeTransIdentity_110 : pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 B) ≤ X.R 2 0 :=
    fun f hf => ((finsuppSingleIff_2 hL X depInProof_135 f).mp hf).1
  have hFinsuppSingleIdentity_2 : U ⊓ pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 B) ≤ submoduleInProof_418 hL G :=
    fun f hf P hP => placeCondition_6 hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := derivationInProof_24 hL _ hFinsuppSingleIdentity_2
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have hkerImpl : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 (B ∪ G)) := by
      intro v
      have hv1 := (finsuppSingleIff_2 hL X depInProof_135 v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (finsuppSingleIff_2 hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with logHeightInProof_8 | hPG
      · exact hv1.2 P logHeightInProof_8
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) hkerImpl
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have e3Impl := Submodule.finrank_sup_add_finrank_inf_eq U (pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 B))
    have e4 : finrank k ↥(U ⊔ pImpl k ((2 : ℤ) • X.K - finsuppSingle_42 B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU hLeTransIdentity_110)
    have pairIdentity := finrankEqGenus_9 hL X ∅ (by simp; omega)
    have f1 := finrankEqGenus_9 hL X B (by omega)
    have f2 := finrankEqGenus_9 hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint hbasisApply]; omega)
    rw [← hR] at pairIdentity
    rw [Finset.card_union_of_disjoint hbasisApply] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at pairIdentity
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((finsuppSingleIff_2 hL X depInProof_135 v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem univEqFilter {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end Arithmetic.FunctionFieldCurves.Pair.PairCardEmptyTheory
