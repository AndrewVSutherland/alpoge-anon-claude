import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveLogDerivatives.TangentVectorBounds.HvSubEqZero
import P.EffectiveLogDerivatives.TangentVectorBounds.DetMapDet
import P.EffectiveLogDerivatives.TangentVectorBounds.BGtInl
import P.EffectiveLogDerivatives.TangentVectorBounds.BGtHspec
import P.EffectiveLogDerivatives.TangentVectorBounds.ElimMatrix
import P.EffectiveLogDerivatives.TangentVectorBounds.HvTangent
import P.EffectiveLogDerivatives.TangentVectorBounds.Restrict

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open NumberField Height MvPolynomial Module Arithmetic.V
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (ValuationCondition Lift Bounded Exceptional AlgOfSize Specialises TangentImpl matrixDet_3 MvPolynomialSmallAevalIsLeftData MvPolynomialCardCondition_9 FieldCharZeroCharZeroQuotData)
open Arithmetic.V.EffectiveForm.Field (SizedImpl FormsNcardCondition)
open Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases (hvSubEqZero detInProof_3 bGtInl bGtHspec hcardInl_2 hvTangent
  htHzero)
open Fintype (card)

private theorem boundedDegree_18 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem algOfSize_6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, boundedDegree_18 hb hg, hx⟩

private theorem powBoundInProof_362 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree_18 hb he, hz⟩

private theorem arithmeticAllDegreesForm_66 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') : MvPolynomialAevalCondition_2 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem submoduleLeExp {g g' : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : SizedImpl g X y c w) (hg : g ≤ g') : SizedImpl g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize_6 (h.size.1 j) hg,
    fun l => algOfSize_6 (h.size.2.1 l) hg, fun i => algOfSize_6 (h.size.2.2 i) hg⟩

private theorem powBoundInProof_215 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (powBoundInProof_215 hG _))

private theorem powLeSize {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (bLePow hG k b'))

private theorem powBoundInProof_185 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (powLeSize hL.1 hi le_rfl).trans (hL.2 b)

private theorem cardBound_9 {G : ℕ → ℕ} (hG : ValuationCondition G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (powBoundInProof_215 hG _)

private theorem cardBound_95 {G : ℕ → ℕ} (hG : ValuationCondition G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

private theorem valueNeZero_306 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : matrixDet_3 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem matrixDetIdentity_2 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : PointImpl K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (hvImpl : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (hNeInProof : matrixDet_3 x v I ≠ 0) :
    matrixDet_3 x' v' I ≠ 0 ∧ z.val (matrixDet_3 x' v' I) = matrixDet_3 x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (hvImpl s (I t)).1 (hinv t)⟩
  have hdetImpl : matrixDet_3 x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold matrixDet_3
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have hHineq : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, pointEq z z.A.zero_mem] at this
      exact valueNeZero_306 hNeInProof t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, pointEq z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hvalImpl : z.val (matrixDet_3 x' v' I) = matrixDet_3 x v I := by
    rw [hdetImpl, pointEq z M.det.2, RingHom.map_det]
    unfold matrixDet_3
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (hvImpl s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, hHineq, ← pointEq z (hvImpl s (I t)).1, (hvImpl s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => hNeInProof ?_, hvalImpl⟩
  rw [← hvalImpl, h0, pointEq z z.A.zero_mem]
  exact map_zero z.φ

private theorem unfoldSumCongrEq_2 {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    infinitePlaceMult j u a b = infinitePlaceMult j' u' a' b' := by
  unfold infinitePlaceMult
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem renameTotalDegreeRenameLe {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : MvPolynomialAevalCondition_2 e r (t ∘ E)) : MvPolynomialAevalCondition_2 e r t := by
  obtain ⟨H, hH, hdegImpl, hFinrankIdentity, logHeightLeFinrank⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans hdegImpl, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact hFinrankIdentity _
  · rw [eval_rename]
    exact logHeightLeFinrank

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem specialisesInProof_8 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises (Sum.elim c' x') (Sum.elim c x)) : Specialises x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem powLeSum_2 (hAddOrderOfEqN : NumberFieldLogCondition) (G : ℕ → ℕ) (hG : ValuationCondition G) (hL : EffectiveForm.SizeCalculus.ModelCondition G)
    (hSR : SizedCharZeroCondition_2 G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : MvPolynomialSmallAevalIsLeftData σ) (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (SubringEtaleLamEtaleRegData : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (aevalEqPolynomial : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (SubringEtaleLamEtaleRegData i)))
    (hS : SizedImpl (G g) X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x')
    (hvImpl : ∀ s l, AlgOfSize (G^[5] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (v' s l))
    (hJImpl : ∀ I, AlgOfSize (G^[5] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (matrixDet_3 x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (matrixDet_2 aevalEqPolynomial (x₀ ∘ I ∘ e)) = matrixDet_3 x' v' I) :
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G^[30] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : PointImpl X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → EffectiveForm.LogDiscrCondition g x v → sizeMvPolynomial (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          MvPolynomialAevalCondition_2 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have depInProof_131 : G g ≤ G^[5] g := by simpa using powLeSize hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // matrixDet_3 x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have hHxIdentity_3 : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have hMatrixDetIdentity_6 : ∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) = matrixDet_3 x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (SubringEtaleLamEtaleRegData i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (cardBound_95 hG B (Fintype.card_subtype_le _) hcard).trans depInProof_131
  obtain ⟨germInProof_17, hMemUnionLeftGt, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x'
    (submoduleLeExp hS depInProof_131) K₀ hfg ι (card σ) aevalEqPolynomial (fun i => x₀ (.inl (SubringEtaleLamEtaleRegData i))) hT₀ B u hnB
    (fun a i => by rw [hHxIdentity_3]; exact algOfSize_6 (hS.size.2.1 _) depInProof_131)
    (fun a => ⟨fun h0 => a.2 (by rw [← hMatrixDetIdentity_6, h0, map_zero]), by rw [hMatrixDetIdentity_6]; exact hJImpl a.1⟩)
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := S.U ⊕ S.T, y := S.vEqAlgebraicIndependent c' (x' ∘ .inl), indep := hS.indep }
  have hAlgOfSizeIdentity_8 : ∀ l, AlgOfSize (G^[6] g) (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact algOfSize_6 h (by simpa using powLeSize hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨germInProof_17 ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (germInProof_17 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le germInProof_17 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have h6Impl : g * g + 2 * g ≤ G^[6] g :=
      (powBoundInProof_215 hG g).trans (by  simpa using powLeSize hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : germInProof_17.card ≤ G^[6] g := by
      have := hMemUnionLeftGt.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have h8Impl : 2 * G^[6] g ≤ G^[7] g := cardBound_9 hG 6 g
    have h9Impl : G^[7] g ≤ G^[30] g := powLeSize hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := hMemUnionLeftGt.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact algOfSize_6 this (powLeSize hG (by norm_num) le_rfl)
    · exact algOfSize_6 (hvImpl p.1 p.2) (powLeSize hG (by norm_num) le_rfl)
    · exact algOfSize_6 (hAlgOfSizeIdentity_8 l) (powLeSize hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc hvv hFilterIdentity hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := hFilterIdentity
  have hSubmoduleIdentity_21 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      hvv s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, matrixDet_3 x v I ≠ 0 → matrixDet_3 x' v' I ≠ 0 ∧ z.val (matrixDet_3 x' v' I) = matrixDet_3 x v I :=
    fun I hI => matrixDetIdentity_2 z hx hSubmoduleIdentity_21 (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with hJdef
  have hfsImpl : infinitePlaceMult (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β)))) (fun β i => z.val (ι (u β i))) a b =
      infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a₀ b₀ := by
    refine unfoldSumCongrEq_2 (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [hMatrixDetIdentity_6]; exact (key _ (ha₀ w)).2
    · rw [hMatrixDetIdentity_6]; exact (key _ (hb₀ w)).2
    · simp only [hHxIdentity_3, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [hJdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have hLogHeightEqSumNonneg_2 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have stdAddCharInProof_11 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast bLePow hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs hFsEqSubAddCancel
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) hFsEqSubAddCancel
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at hFsEqSubAddCancel
      exact hFsEqSubAddCancel
    nlinarith
  have hLeTransIdentity_72 : 0 ≤ J := Finset.sum_nonneg fun l _ => valueNonneg_2 _
  have hCompletionIdentityEqUnfold : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_302 : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast powLeSize hG (by norm_num) le_rfl
  have hEvalIdentity_2 := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((hAddOrderOfEqN F).2.1 _ _ (by exact_mod_cast hPowEqBy_302)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right hPowEqBy_302 (valueNonneg_2 _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => valueNonneg_2 (x i)) (Finset.mem_univ l))
    a b (by rw [hfsImpl]; exact_mod_cast hineq _ hlt)
  · have hEvalGtInl : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ SubringEtaleLamEtaleRegData :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [hEvalGtInl, ← Function.iterate_succ_apply' G 5] at hEvalIdentity_2
    obtain ⟨H, hH, hdegImpl, hFinrankIdentity, logHeightLeFinrank⟩ := renameTotalDegreeRenameLe SubringEtaleLamEtaleRegData hEvalIdentity_2
    exact ⟨H, hH, hdegImpl.trans (powLeSize hG (by norm_num) le_rfl), hFinrankIdentity, logHeightLeFinrank⟩
  · exact powLeSize hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast bLePow hG 6 g'
    nlinarith


theorem basisBGt : EffectiveFormLiftCondition_4 := by
  intro hAddOrderOfEqN hTB G G' hL logHeightInProof_12 hLogLePow_16 hCompInProof_9 hPW hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT isIntegralInProof_181 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', SubringEtaleLamEtaleRegData, hNormLeT, hLogLeZ, hSp, kInProof⟩ := hCompInProof_9 g σ ν F ρ S x v c hcard hρ hS hT isIntegralInProof_181
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (powBoundInProof_362 (bGtInl G hG logHeightInProof_12 g σ ν F S X c' x' c x hLogLeZ hSp hind)
      (powBoundInProof_185 hL (by norm_num) g))
  obtain ⟨v', hT', hv', hJImpl⟩ := hcardInl_2 G hG logHeightInProof_12 hLogLePow_16 g σ ν ρ S X c' x' hcard hρ hLogLeZ kInProof
    (detInProof_3 σ ν X.K F ρ x' x (specialisesInProof_8 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, aevalEqPolynomial, x₀, e, hFG, hCoordIdentity_2, hjacImpl⟩ := htHzero hvSubEqZero hTB σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, naturalInProof_44, hElimCompInr, hrel⟩ :=
    powLeSum_2 hAddOrderOfEqN G hG logHeightInProof_12 hSR g σ ν S X c' x' v' SubringEtaleLamEtaleRegData K₀ ι aevalEqPolynomial x₀ e hcard hNormLeT hLogLeZ hv' hJImpl hFG hCoordIdentity_2 hjacImpl
  rcases bGtHspec G hG logHeightInProof_12 hPW g σ ν S X c' x' 𝒢 hLogLeZ naturalInProof_44 F c x hSp with hE | ⟨z, hHbmax, hzcImpl, hzx⟩
  · exact .inr (.inl (powBoundInProof_362 hE (powBoundInProof_185 hL (by norm_num) g)))
  have hvalImpl := hvTangent hvSubEqZero σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => hHbmax _ (hElimCompInr s l)
  have hle : G^[60] g' ≤ G' g' := powBoundInProof_185 hL (by norm_num) g'
  refine .inr (.inr (arithmeticAllDegreesForm_66 (hrel F g' r hg' hr z x v c hHbmax hzx hzcImpl hvalImpl hV ?_ ?_)
    (powBoundInProof_185 hL (by norm_num) g)))
  · exact ((hAddOrderOfEqN F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (valueNonneg_2 _)).trans (hc j)

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
