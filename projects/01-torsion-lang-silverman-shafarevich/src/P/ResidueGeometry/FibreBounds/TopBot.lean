import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.FibreBounds.TopBot4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_51

theorem injectiveGt_8 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section ValuationFilterCondition

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem topIdentity_62 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNeInProof
    have h : top β' ≠ top β := fun h => hNeInProof (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem matrixEqTop_2 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixInProof_83 top bot t w α = matrixInProof_163 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixInProof_83, matrixInProof_163, topIdentity_62 hinj β]
    simp
  · simp [matrixInProof_83, matrixInProof_163, hsep]

theorem topIdentity_22 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixInProof_163 (top β) (bot β) (t' - u) (matrixInProof_83 top bot u w) α = matrixInProof_163 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixInProof_83, matrixInProof_163, topIdentity_62 hinj β]
    simp [hsep]
    ring
  · simp [matrixInProof_83, matrixInProof_163, hsep]

theorem topEqMatrix_5 (β : B) (t' u : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    matrixInProof_163 (top β) (bot β) (t' - u) (matrixInProof_83 top bot u w) α = matrixInProof_83 top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [matrixInProof_163, matrixInProof_83, h]

end ValuationFilterCondition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → MixedSampleSpace → ZMod (p ^ n)}

theorem rangeEmbeddingEq (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) (hM' : OrthonormalCondition M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZImpl hM hs, hr.sub Z M' (Function.Embedding.subtype S) a hZImpl hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem matrixEqZero_160 [DecidableEq σ] (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : conePairing (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b hZImpl hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [Ultralimits.cardEqT, hxy]
  · simp [hb y hy]

theorem matrixEqPow_29 [DecidableEq σ] (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) (hM' : OrthonormalCondition M') {a e : σ × Fin n → ℝ≥0}
    (hSingleIdentityDivisibility : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    conePairing (ξ Z M a) (ξ Z M e) = radius (ξ Z M' e) ^ 2 := by
  have hsq : radius (ξ Z M' e) ^ 2 = conePairing (ξ Z M' e) (ξ Z M' e) := by simp [RadialMetricAction.conePairing]
  rw [hsq, hr.gram Z M a e hZImpl hM, hr.gram Z M' e e hZImpl hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [hSingleIdentityDivisibility x (hxy ▸ hy)]
    · simp [Ultralimits.cardEqT, hxy]
  · simp [he y hy]

end PrimeNeZeroCondition_51

open Classical in
theorem topBot_17 : PrimeNeZeroCondition_51 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c hZImpl hw hinj hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, OrthonormalCondition (matrixInProof_83 top bot t w) := fun t => GaussianGeometryMethod.SubmoduleTopCondition.matrixTop hinj t hw
  have hTopIdentity_14 : ∀ (t : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}, OrthonormalCondition M → OrthonormalCondition (matrixInProof_163 (top β) (bot β) t M) :=
    fun t _ hM => GaussianGeometryMethod.SubmoduleTopCondition.matrixTop (PrimeNeZeroCondition_51.injectiveGt_8 (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := subInProof_51 (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have hSingleIdentityDivisibility : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have onePoint_33 : ∀ t, ξ Z (matrixInProof_83 top bot t w) e = ξ Z (matrixInProof_163 (top β) (bot β) t w) e := fun t =>
    PrimeNeZeroCondition_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopIdentity_14 t hw) (PrimeNeZeroCondition_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (onePoint_33 s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBImpl
    exact ht ((hB t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1.trans (onePoint_33 _).symm)
  have torsionPoints : c.ringHomEqSupport ≤ topBot_3 κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · intro β' _ hNeInProof
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hNeInProof (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeInProof (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvImpl : ∀ v, conePairing (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) e) ≤
      c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    set u : WittVectorSubfieldCarrier p := (N v : WittVectorSubfieldCarrier p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [hSingleIdentityDivisibility x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have hptImpl : onePointAlgebraicClosure (N v : ZMod p) = ((u.coeff 0 : ResidueGeometry.PrimeFieldClosure p) : OnePoint (ResidueGeometry.PrimeFieldClosure p)) := by
      simp only [onePointAlgebraicClosure, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : radius (ξ Z w e) ^ 2 ≤ c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot u w) e) := by
      rw [hptImpl, onePoint_33]
      exact (hB _ huB u rfl).2
    have hcst : conePairing (BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) (ξ Z (matrixInProof_83 top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (BinaryForms.submonoidEnd.tendstoGtMatrix _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : ResidueGeometry.PrimeFieldClosure p => (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBImpl
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : OrthonormalCondition (matrixInProof_163 (top β) (bot β) (t' - u) (matrixInProof_83 top bot u w)) := hTopIdentity_14 _ (hframe u)
        have h1 := PrimeNeZeroCondition_51.rangeEmbeddingEq hr hZImpl (fun α => ¬ S α) hw' (hframe u)
          (PrimeNeZeroCondition_51.topEqMatrix_5 β t' u w) hr0
        have h2 := PrimeNeZeroCondition_51.rangeEmbeddingEq hr hZImpl S hw' (hTopIdentity_14 t' hw)
          (PrimeNeZeroCondition_51.topIdentity_22 hinj β t' u w) he0
        beta_reduce
        rw [BinaryForms.submonoidEnd.zIdentity_3, (hB t htBImpl t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (PrimeNeZeroCondition_51.matrixEqZero_160 hr hZImpl S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (matrixInProof_83 top bot u w) a = ξ Z (matrixInProof_83 top bot u w) e ⊞₂ ξ Z (matrixInProof_83 top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r hZImpl (hframe u)
    have prodMulDistribHprod := BinaryForms.submonoidEnd.addBound_8 c (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot u w) e) (ξ Z (matrixInProof_83 top bot u w) r)
    rw [hcst, ← hza] at prodMulDistribHprod
    rw [PrimeNeZeroCondition_51.matrixEqPow_29 hr hZImpl S (hframe u) hw hSingleIdentityDivisibility he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hvImpl v
  linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
