module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Indep
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.IsIntegralGtDet
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.DegAeval
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm OptionEquivRightApplyOptionEquivTheory

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀)

private theorem isIntegralGtDet_2 {G : ℕ → ℕ} (hint : SizeCalculus.Integral G) (E : FieldCharZeroCharZeroQuotData)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.FamImpl g c)
    (ha : E.FamImpl g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (rEqZero : f ≠ 0)
    (hdetImpl : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (hMatrixGt_2 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (heightLeFinrank : AlgOfSize g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', AlgOfSize g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (isIntegralGtDet hint E g c a hc ha hcard D hK w s f hw hs hs0 rEqZero hdetImpl
    (fun J => ?_) heightLeFinrank hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert hMatrixGt_2 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def NumberFieldMvPolynomialRelationsData.mvPolynomialInProof_320 : Unit → IsDomainHenselianLocalRingCondition.Z.K := fun _ => IsDomainHenselianLocalRingCondition.w EffectiveFormCarrier.aevalIdentity_4

open Classical in
def NumberFieldMvPolynomialRelationsData.aevalSpecialise (ω : MvPolynomialHomogeneousIsData_2 ρ) (b : B) (f₀ : IsDomainHenselianLocalRingCondition.Z.K) :
    Fin (r + 1) ⊕ (IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b) →
      IsDomainHenselianLocalRingCondition.Z.K :=
  Sum.elim (fun l => IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b)) fun f => f / f₀

theorem NumberFieldMvPolynomialRelationsData.algebraMapMemGen_3 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k IsDomainHenselianLocalRingCondition.Z.K c ∈ gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k IsDomainHenselianLocalRingCondition.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k IsDomainHenselianLocalRingCondition.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 = {algebraMap k IsDomainHenselianLocalRingCondition.Z.K θ} := by
    ext
    simp [NumberFieldMvPolynomialRelationsData.mvPolynomialInProof_320, IsDomainHenselianLocalRingCondition.hAevalIdentityEqAlgebraMap, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem NumberFieldMvPolynomialRelationsData.algebraMapIdentity_19 {a : IsDomainHenselianLocalRingCondition.Z.K} (ha : a ∈ gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) :
    ∃ c : k, algebraMap k IsDomainHenselianLocalRingCondition.Z.K c = a := by
  have hle : gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 ≤ (algebraMap k IsDomainHenselianLocalRingCondition.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [NumberFieldMvPolynomialRelationsData.mvPolynomialInProof_320, IsDomainHenselianLocalRingCondition.hAevalIdentityEqAlgebraMap]⟩
  exact hle ha

theorem NumberFieldMvPolynomialRelationsData.boxIdentity_2 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : MvPolynomialHomogeneousIsData_2 ρ) (b : B)
    (f₀ : IsDomainHenselianLocalRingCondition.Z.K) {x : IsDomainHenselianLocalRingCondition.Z.K} (hx : x ∈ IsDomainHenselianLocalRingCondition.Z.chartImpl b) :
    x ∈ Algebra.adjoin (gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) (Set.range (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) = IsDomainHenselianLocalRingCondition.Z.ξ l / IsDomainHenselianLocalRingCondition.Z.ξ b := by
      rw [eq_div_iff (IsDomainHenselianLocalRingCondition.valueNeZero_65 b), IsDomainHenselianLocalRingCondition.mulIdentity_391]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [NumberFieldMvPolynomialRelationsData.aevalSpecialise, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, IsDomainHenselianLocalRingCondition.algebraMapMemGen_3 hθ c⟩ : gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem NumberFieldMvPolynomialRelationsData.vMemSubmodule_8 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : MvPolynomialHomogeneousIsData_2 ρ)
    (b : B) (f₀ : IsDomainHenselianLocalRingCondition.Z.K) {v : Fin IsDomainHenselianLocalRingCondition.Z.n → IsDomainHenselianLocalRingCondition.Z.K} (hvImpl : v ∈ IsDomainHenselianLocalRingCondition.Z.funcGtCardIdentity b) :
    v ∈ Submodule.span (Algebra.adjoin (gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) (Set.range (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) (Set.range (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀)),
        y = fun i => IsDomainHenselianLocalRingCondition.Z.D i u} := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, IsDomainHenselianLocalRingCondition.boxIdentity_2 hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, IsDomainHenselianLocalRingCondition.boxIdentity_2 hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) (Set.range (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀))) hx

open Classical in
theorem NumberFieldMvPolynomialRelationsData.cardLePow_56 (hG : ValuationCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m) {ω : MvPolynomialHomogeneousIsData_2 ρ}
    (hLe_66 : ω.g ≤ IsDomainHenselianLocalRingCondition.m) (t : IsDomainHenselianLocalRingCondition.Z.K) (b : Fin (r + 1)) :
    (IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) t e b).card ≤ G^[3] IsDomainHenselianLocalRingCondition.m := by
  have hn : IsDomainHenselianLocalRingCondition.Z.n ≤ IsDomainHenselianLocalRingCondition.m := (Nat.le_succ_of_le IsDomainHenselianLocalRingCondition.addBound_6).trans hr
  have h1 : ω.g ^ IsDomainHenselianLocalRingCondition.Z.n ≤ G^[1] IsDomainHenselianLocalRingCondition.m := hG.derivIdealSheafIterate_pow_le (i := 0) hLe_66 hn
  have h2 : ω.g ^ IsDomainHenselianLocalRingCondition.Z.n * IsDomainHenselianLocalRingCondition.Z.n ≤ G^[2] IsDomainHenselianLocalRingCondition.m := hG.mulLeMax h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.add_memInProof (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem NumberFieldMvPolynomialRelationsData.indepFam (hG : ValuationCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m) :
    IsDomainHenselianLocalRingCondition.indepInProof_4.FamImpl (G^[5] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 :=
  ⟨(Nat.le_succ_of_le IsDomainHenselianLocalRingCondition.cardLeR_2).trans (hr.trans (hG.bLePow 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.bLePow 5 _))),
    fun _ => AlgOfSize.mono (hG.powLeSize (i := 1) (by norm_num) le_rfl) (IsDomainHenselianLocalRingCondition.size _)⟩

open Classical in
theorem NumberFieldMvPolynomialRelationsData.indepLePow (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m)
    {ω : MvPolynomialHomogeneousIsData_2 ρ} {g : ℕ} (hg : g ≤ G IsDomainHenselianLocalRingCondition.m) (hLe_66 : ω.g ≤ IsDomainHenselianLocalRingCondition.m)
    (hc : ∀ a b l, ∃ q, Bounded g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (heightLeFinrank : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : IsDomainHenselianLocalRingCondition.Z.K}
    (hf₀ : f₀ ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b)
    (rEqZero : f₀ ≠ 0) :
    IsDomainHenselianLocalRingCondition.indepInProof_4.FamImpl (G^[5] IsDomainHenselianLocalRingCondition.m) (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b)) + 1 ≤
        G^[5] IsDomainHenselianLocalRingCondition.m := by
  have depCondition_6 : 1 ≤ G^[4] IsDomainHenselianLocalRingCondition.m := le_trans (by omega) (hr.trans (hG.bLePow 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b)) + 1 ≤
      G^[5] IsDomainHenselianLocalRingCondition.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := IsDomainHenselianLocalRingCondition.cardLePow_56 hG hr hLe_66 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] IsDomainHenselianLocalRingCondition.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : IsDomainHenselianLocalRingCondition.m + 1 ≤ IsDomainHenselianLocalRingCondition.m + 2).trans
        ((hG.addBound_4 _).trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.add_memInProof h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.powLeSize (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le IsDomainHenselianLocalRingCondition.cardLeR_2).trans (hr.trans (hG.bLePow 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact AlgOfSize.mono (hG.powLeSize (i := 1) (by norm_num) le_rfl) (IsDomainHenselianLocalRingCondition.size _)
  · exact algOfSizeAeval_2 hframesInProof _ depCondition_6 (IsDomainHenselianLocalRingCondition.algOfSizeIndep hG hframesInProof hr hg hc hs heightLeFinrank hB b hf)
      (IsDomainHenselianLocalRingCondition.algOfSizeIndep hG hframesInProof hr hg hc hs heightLeFinrank hB b hf₀) rEqZero

open Classical in
theorem NumberFieldMvPolynomialRelationsData.isIntegralAdjoin_32 (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) (hr : r + 1 ≤ IsDomainHenselianLocalRingCondition.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : MvPolynomialHomogeneousIsData_2 ρ} {g : ℕ} (hg : g ≤ G IsDomainHenselianLocalRingCondition.m)
    (hLe_66 : ω.g ≤ IsDomainHenselianLocalRingCondition.m) (hc : ∀ a b l, ∃ q, Bounded g q ∧ specialise θ q = ω.c a b l)
    (hs : (specialise θ qs).IsHomogeneous e) (heightLeFinrank : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : IsDomainHenselianLocalRingCondition.Z.K}
    (hf₀ : f₀ ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b)
    (rEqZero : f₀ ≠ 0) (I : Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) (Set.range (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀)))
      ((IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I / f₀) ^ (G^[6] IsDomainHenselianLocalRingCondition.m) / IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b)) := by
  set A := Algebra.adjoin (gen IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320) (Set.range (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀))
  set s := IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b)
  set t := aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)
  have hs0 : s ≠ 0 := IsDomainHenselianLocalRingCondition.valueNeZero_184 hs heightLeFinrank hB b
  have hsub : ∀ f ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have hMatrixGt : ∀ I, IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] IsDomainHenselianLocalRingCondition.m, IsIntegral A ((IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] IsDomainHenselianLocalRingCondition.m = (G^[6] IsDomainHenselianLocalRingCondition.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (hMatrixGt I)⟩)).pow _).mul hint
  by_cases hn : IsDomainHenselianLocalRingCondition.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (IsDomainHenselianLocalRingCondition.Z.isAlgebraicInProof_62 hn _).isIntegral.tower_top⟩
  have hDvdIdentity : IsDomainHenselianLocalRingCondition.m ≤ G^[5] IsDomainHenselianLocalRingCondition.m := hG.bLePow 5 _
  have depCondition_6 : 1 ≤ G^[4] IsDomainHenselianLocalRingCondition.m := le_trans (by omega) (hr.trans (hG.bLePow 4 _))
  have hsize := fun {f} (hf : f ∈ IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) t e b) =>
    IsDomainHenselianLocalRingCondition.algOfSizeIndep hG hframesInProof hr hg hc hs heightLeFinrank hB b hf
  obtain ⟨hHcard_12, hcard⟩ := IsDomainHenselianLocalRingCondition.indepLePow hG hframesInProof hr hg hLe_66 hc hs heightLeFinrank hB b hf₀ rEqZero
  have hIndepFamIdentity := IsDomainHenselianLocalRingCondition.indepFam hG hr
  have hK : ∀ x : IsDomainHenselianLocalRingCondition.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := IsDomainHenselianLocalRingCondition.Z.chartIdentity_3 b (IsDomainHenselianLocalRingCondition.valueNeZero_65 b) x
    exact ⟨p, IsDomainHenselianLocalRingCondition.boxIdentity_2 hθ ω b f₀ hp, q, IsDomainHenselianLocalRingCondition.boxIdentity_2 hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => IsDomainHenselianLocalRingCondition.Z.D i u} :=
    fun j => IsDomainHenselianLocalRingCondition.vMemSubmodule_8 hθ ω b f₀
      ((degAeval k r ι ρ deg hρ ω IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.eqns).1 j b (IsDomainHenselianLocalRingCondition.valueNeZero_65 b))
  have hsA : s ∈ A := by
    have h := IsDomainHenselianLocalRingCondition.Z.aevalIdentity_85 _ hs b (IsDomainHenselianLocalRingCondition.valueNeZero_65 b)
    rw [← IsDomainHenselianLocalRingCondition.powEqAeval_2 b, mul_div_cancel_right₀ _ (pow_ne_zero _ (IsDomainHenselianLocalRingCondition.valueNeZero_65 b))] at h
    exact IsDomainHenselianLocalRingCondition.boxIdentity_2 hθ ω b f₀ h.2
  have hMatrixGt_2 : ∀ (J : Fin IsDomainHenselianLocalRingCondition.Z.n → Fin ω.g) (i₀ : Fin IsDomainHenselianLocalRingCondition.Z.n),
      (Matrix.updateRow (Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (J i)) i₀
        fun i => IsDomainHenselianLocalRingCondition.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => IsDomainHenselianLocalRingCondition.Z.D i s / s) = IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 t e b :=
      funext fun i => (IsDomainHenselianLocalRingCondition.aevalIdentity_305 b i).symm
    have hm : IsDomainHenselianLocalRingCondition.Z.matrixUpdateRow (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 t e b) J i₀ ∈
        IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have hAlgOfSizeIdentity_66 : AlgOfSize (G^[5] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y s⁻¹ :=
    AlgOfSize.mono (hG.powLeSize (i := 2) (j := 5) (by norm_num) le_rfl)
      (hframesInProof.algOfSizeNatAbs.fderivIdentity (IsDomainHenselianLocalRingCondition.size _))
  have hyz : ∀ I, AlgOfSize (G^[5] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.indepInProof_4.y (IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : IsDomainHenselianLocalRingCondition.Z.adjugateEqPerm (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) I = 0
    · rw [h0, div_zero]
      exact AlgOfSize.mono (le_trans (by omega : 2 ≤ IsDomainHenselianLocalRingCondition.m + 2) ((hG.addBound_4 _).trans
        (hG.powLeSize (i := 1) (j := 5) (by norm_num) le_rfl)))
        (algOfSize_18 _ (Or.inl rfl))
    · exact algOfSizeAeval_2 hframesInProof _ depCondition_6 (hsize hf₀) (hsize (hMatrixGt I)) h0
  obtain ⟨N, hN, hint⟩ := isIntegralGtDet_2 hframesInProof.valuationLeMul IsDomainHenselianLocalRingCondition.indepInProof_4
    (G^[5] IsDomainHenselianLocalRingCondition.m) IsDomainHenselianLocalRingCondition.mvPolynomialInProof_320 (IsDomainHenselianLocalRingCondition.aevalSpecialise ω b f₀) hIndepFamIdentity hHcard_12 hcard (Nat.pos_of_ne_zero hn)
    IsDomainHenselianLocalRingCondition.Z.D hK (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) s f₀ hw hsA hs0 rEqZero (fun I => hsub _ (hMatrixGt I)) hMatrixGt_2 hAlgOfSizeIdentity_66
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
