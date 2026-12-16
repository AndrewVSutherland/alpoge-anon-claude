module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

namespace InterSubsetInterComplInterTheory

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev integralClosureLocalRing (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) : (Fin g → ℂ) → ℂ :=
  mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev equivRefl_4 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem mulIdentity_496 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    integralClosureLocalRing i τ (P * Q) z = integralClosureLocalRing i τ P z * integralClosureLocalRing i τ Q z := by
  simp [integralClosureLocalRing, mvPolynomialEval_3, MvPolynomial.eval₂_mul]

theorem addIdentity_320 (P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    integralClosureLocalRing i τ (P + Q) z = integralClosureLocalRing i τ P z + integralClosureLocalRing i τ Q z := by
  simp [integralClosureLocalRing, mvPolynomialEval_3, MvPolynomial.eval₂_add]

theorem valueEqZero_369 (hρ : RingHomKerCondition L i τ M F ρ)
    {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    integralClosureLocalRing i τ P z = 0 := by
  have hP : P ∈ idealMvPolynomial_3 L i τ M := by
    rw [← show RingHom.ker ρ = idealMvPolynomial_3 L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [integralClosureLocalRing, mvPolynomialEval_3, Equiv.refl_apply, one_mul]
  rw [show (fun c => expInProof_2 M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => expInProof_2 M τ z c) from rfl, ← h2]
  simpa using h1

theorem differentiableInProof_24
    (hθ : ∀ c, Differentiable ℂ fun z => expInProof_2 M τ z c)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) : Differentiable ℂ (integralClosureLocalRing i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : integralClosureLocalRing i τ (MvPolynomial.C a : MvPolynomial (CharZeroDerivationRankGermData g M) L) =
        fun _ => i a :=
      funext fun z => by simp [mvPolynomialEval_3]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : integralClosureLocalRing i τ (p + q) = fun z => integralClosureLocalRing i τ p z + integralClosureLocalRing i τ q z :=
      funext fun z => addIdentity_320 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : integralClosureLocalRing i τ (p * MvPolynomial.X c) =
        fun z => integralClosureLocalRing i τ p z * expInProof_2 M τ z c := by
      funext z
      rw [mulIdentity_496]
      simp [integralClosureLocalRing, mvPolynomialEval_3]
    rw [this]
    exact hp.mul (hθ c)

theorem evalDistinct_4 {hM : 0 < M} (k : intermediateFieldInProof_4 hM ρ) :
    ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure UltrafilterTendstoTendstoCharZero (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) : Prop where
  cone : RingHomKerCondition L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => expInProof_2 M τ z c
  hQNotMem : ∀ Q, Q ∉ idealMvPolynomial_3 L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) Q ≠ 0

def filterInProof_15 (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, h0Impl, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 h0Impl,
      Set.inter_subset_inter hs ht⟩

theorem filterInProof_26 {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in filterInProof_15 g, p z) :
    ∀ᶠ z in filterInProof_15 g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem measureMonoNull {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in filterInProof_15 g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem valueNeZero_613 (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in filterInProof_15 g, integralClosureLocalRing i τ Q z ≠ 0 := by
  have hrel : Q ∉ idealMvPolynomial_3 L i τ M := by
    rw [← show RingHom.ker ρ = idealMvPolynomial_3 L i τ M from hS.cone]
    exact hQ
  have hae := hS.hQNotMem Q hrel
  have heq : ∀ z, integralClosureLocalRing i τ Q z =
      MvPolynomial.eval₂ i (fun c => expInProof_2 M τ z c) Q := fun z => by
    simp [integralClosureLocalRing, mvPolynomialEval_3]
  refine ⟨{z | integralClosureLocalRing i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (differentiableInProof_24 hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem equivReflDistinct (hS : UltrafilterTendstoTendstoCharZero i τ ρ) {k : F}
    {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in filterInProof_15 g, integralClosureLocalRing i τ Q z ≠ 0 ∧
      equivRefl_4 i τ ρ k z = integralClosureLocalRing i τ P z / integralClosureLocalRing i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, equivRefl_4 i τ ρ k z =
      integralClosureLocalRing i τ hex.choose.1 z / integralClosureLocalRing i τ hex.choose.2 z := by
    intro z
    simp only [equivRefl_4, mvPolynomialInProof_34]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, integralClosureLocalRing i τ hex.choose.1 z * integralClosureLocalRing i τ Q z =
      integralClosureLocalRing i τ P z * integralClosureLocalRing i τ hex.choose.2 z := by
    intro z
    have h0 := valueEqZero_369 hS.cone hρ z
    rw [← mulIdentity_496, ← mulIdentity_496]
    rw [← sub_eq_zero]
    simpa [integralClosureLocalRing, mvPolynomialEval_3, MvPolynomial.eval₂_sub] using h0
  filter_upwards [valueNeZero_613 hS hQ, valueNeZero_613 hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev equivRefl_2 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : intermediateFieldInProof_4 hM ρ) : (Fin g → ℂ) → ℂ :=
  mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem mvPolynomialEvalEq (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    integralClosureLocalRing i τ (-P) z = -integralClosureLocalRing i τ P z := by
  simp [integralClosureLocalRing, mvPolynomialEval_3, MvPolynomial.eval₂_neg]

theorem mvPolynomialIdentity_225 (l : L) (z : Fin g → ℂ) :
    integralClosureLocalRing i τ (MvPolynomial.C l : MvPolynomial (CharZeroDerivationRankGermData g M) L) z = i l := by
  simp [integralClosureLocalRing, mvPolynomialEval_3]

theorem equivReflIdentity_3 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a b : intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (a + b) z = equivRefl_2 i τ a z + equivRefl_2 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := evalDistinct_4 a
  obtain ⟨P', Q', hQ', hb⟩ := evalDistinct_4 b
  have hAddBound_19 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : intermediateFieldInProof_4 hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [equivReflDistinct hS hQ ha, equivReflDistinct hS hQ' hb,
    equivReflDistinct hS hAddBound_19 hab] with z h1 h2 h3
  change equivRefl_4 i τ ρ _ z = equivRefl_4 i τ ρ _ z + equivRefl_4 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, addIdentity_320, mulIdentity_496, mulIdentity_496, mulIdentity_496]
  have := h1.1
  have := h2.1
  field_simp

theorem equivReflIdentity (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a b : intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (a * b) z = equivRefl_2 i τ a z * equivRefl_2 i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := evalDistinct_4 a
  obtain ⟨P', Q', hQ', hb⟩ := evalDistinct_4 b
  have hAddBound_19 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : intermediateFieldInProof_4 hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [equivReflDistinct hS hQ ha, equivReflDistinct hS hQ' hb,
    equivReflDistinct hS hAddBound_19 hab] with z h1 h2 h3
  change equivRefl_4 i τ ρ _ z = equivRefl_4 i τ ρ _ z * equivRefl_4 i τ ρ _ z
  rw [h1.2, h2.2, h3.2, mulIdentity_496, mulIdentity_496, mul_div_mul_comm]

theorem equivReflIdentity_7 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a : intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (-a) z = -equivRefl_2 i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := evalDistinct_4 a
  have hna : ((-a : intermediateFieldInProof_4 hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [equivReflDistinct hS hQ ha, equivReflDistinct hS hQ hna] with z h1 h2
  change equivRefl_4 i τ ρ _ z = -equivRefl_4 i τ ρ _ z
  rw [h1.2, h2.2, mvPolynomialEvalEq, neg_div]

theorem equivReflIdentity_9 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a : intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ a⁻¹ z = (equivRefl_2 i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := evalDistinct_4 a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : intermediateFieldInProof_4    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have h10Impl : ρ (1 : MvPolynomial (CharZeroDerivationRankGermData g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [equivReflDistinct       hS h10Impl ha', equivReflDistinct hS h10Impl hia] with z h1 h2
    change equivRefl_4 i τ ρ _ z =    (equivRefl_4 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [integralClosureLocalRing, mvPolynomialEval_3]
  · have hia : ((a⁻¹ : intermediateFieldInProof_4 hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [equivReflDistinct hS hQ ha, equivReflDistinct hS hP hia] with z h1 h2
    change equivRefl_4 i τ ρ _ z = (equivRefl_4 i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem equivReflIdentity_2 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (l : L) :
    ∀ᶠ z in filterInProof_15 g,
      equivRefl_2 i τ (algebraMap L (intermediateFieldInProof_4 hM ρ) l) z = i l := by
  have h10Impl : ρ (1 : MvPolynomial (CharZeroDerivationRankGermData g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (intermediateFieldInProof_4 hM ρ) l : intermediateFieldInProof_4 hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [equivReflDistinct hS h10Impl hl] with z h1
  change equivRefl_4 i τ ρ _ z = _
  rw [h1.2, mvPolynomialIdentity_225]
  simp [integralClosureLocalRing, mvPolynomialEval_3]

theorem equivReflNeZero (hS : UltrafilterTendstoTendstoCharZero i τ ρ) {a : intermediateFieldInProof_4 hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := evalDistinct_4 a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [equivReflDistinct hS hQ hPQ, valueNeZero_613 hS hP] with z h1 h2
  change equivRefl_4 i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem filterDifferentiableAt (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a : intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, DifferentiableAt ℂ (equivRefl_2 i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := evalDistinct_4 a
  filter_upwards [filterInProof_26 (equivReflDistinct hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => integralClosureLocalRing i τ P w * (integralClosureLocalRing i τ Q w)⁻¹) z :=
    ((differentiableInProof_24 hS.differentiable P) z).mul
      (((differentiableInProof_24 hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change equivRefl_4 i τ ρ _ w = integralClosureLocalRing i τ P w * (integralClosureLocalRing i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem equivReflIdentity_4 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, equivRefl_2 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [equivReflIdentity_2 (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, equivReflIdentity_3 hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem equivReflIdentity_10 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → intermediateFieldInProof_4 hM ρ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, equivRefl_2 i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [equivReflIdentity_2 (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, equivReflIdentity hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem equivReflIdentity_5 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (a : intermediateFieldInProof_4 hM ρ) (n : ℕ) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (a ^ n) z = equivRefl_2 i τ a z ^ n := by
  filter_upwards [equivReflIdentity_10 hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem equivReflEqMatrix (hS : UltrafilterTendstoTendstoCharZero i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (intermediateFieldInProof_4 hM ρ)) :
    ∀ᶠ z in filterInProof_15 g,
      equivRefl_2 i τ A.det z = (Matrix.of fun j k => equivRefl_2 i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in filterInProof_15 g, ∀ σ : Equiv.Perm (Fin n),
      equivRefl_2 i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, equivRefl_2 i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [equivReflIdentity_10 hS Finset.univ (fun j => A (σ j) j),
      equivReflIdentity_7 hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, equivReflIdentity_4 hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end InterSubsetInterComplInterTheory

end Arithmetic.AbelianHeights
