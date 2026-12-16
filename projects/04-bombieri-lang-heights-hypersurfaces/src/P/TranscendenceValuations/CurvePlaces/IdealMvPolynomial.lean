import P.TranscendenceValuations.TranscendenceBasisExistence.GeneralPositionUniformBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds.DerivativeMonomialSuccGenTheory
open MvPolynomial IntermediateField DynamicalSetting Set UniformBounds.GeneralPosition
variable {k : Type} [Field k] {N : ℕ}

theorem encardBound_3 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def idealMvPolynomial_28 (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem evalIff_22 {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ idealMvPolynomial_28 Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [idealMvPolynomial_28, Ideal.mem_iInf, RingHom.mem_ker]
theorem isPrimeInProof_5 {X Z : Set (Fin N → k)} (h : Irred X Z) : (idealMvPolynomial_28 Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using evalIff_22.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [evalIff_22] using h.2.2 A B (evalIff_22.1 q)
theorem heightLeN {X Z : Set (Fin N → k)} (h : Irred X Z) : (idealMvPolynomial_28 Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (isPrimeInProof_5 h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem zSubsetX {X Z : Set (Fin N → k)} (h : Irred X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem univInProof_2 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition.CutOutInWeight δ X) : GeneralPosition.CutOutInWeight δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem generalPositionDominates {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition.Dominates δ X) : GeneralPosition.Dominates δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem adjoinEqTop (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ GeneralPosition.CutOutInWeight B Z)
    (aevalIdentity : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → GeneralPosition.Dominates δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ GeneralPosition.points K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → (∀ Z, Irred X Z → (N : ℕ∞) < (idealMvPolynomial_28 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ GeneralPosition.points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, GeneralPosition.CutOutInWeight e Z ∧ ¬ GeneralPosition.Dominates (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z hZImpl => ((h Z (h3 Z hZImpl).1).not_ge ?_).elim⟩
    simpa using heightLeN (h3 Z hZImpl).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := aevalIdentity (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ GeneralPosition.points K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred X Y ∧ ∃ e ≤ B₁ + B₃, GeneralPosition.CutOutInWeight e Y ∧ ¬ GeneralPosition.Dominates (μ e) Y := fun Z hZImpl => by
      obtain ⟨iZ, matrixInProof_81⟩ := powMemAddSubmonoid Z hZImpl
      by_cases q : GeneralPosition.Dominates (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, p3Impl⟩ := h₂ K hK Z (univInProof_2 (le_max_left _ _) matrixInProof_81) (generalPositionDominates (le_max_right _ _) q)
        obtain ⟨𝒴, y1Impl, y2, hRLeY⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := matrixInProof_81
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := isPrimeInProof_5 iZ
            have := isPrimeInProof_5 iY
            have lt : idealMvPolynomial_28 Z < idealMvPolynomial_28 Y := ⟨fun A hA => evalIff_22.2 fun y hy => evalIff_22.1 hA y (zSubsetX iY hy).1,
              fun le => p2 (evalIff_22.1 (le (evalIff_22.2 fun y hy => (zSubsetX iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, y1Impl.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, p3Impl y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, ratFunc_6, oneLeMulOfOneLeOfOneLe⟩ := hRLeY Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), ratFunc_6, oneLeMulOfOneLeOfOneLe⟩
        obtain ⟨T, -, hT⟩ := ratFunc_6
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨zSubsetX iZ (zSubsetX iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, matrixInProof_81, q⟩
    choose! f f1 f2 f3Impl using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encardBound_3 (finite_of_encard_le_coe z1Impl) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' z1Impl le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, hZImpl, subringInProof_101⟩ := z2Impl.ge hx.1
      obtain ⟨Y, hY, toNNRealInProof_9⟩ := f2 Z hZImpl ⟨subringInProof_101, hx.2⟩
      exact ⟨Y, mem_biUnion hZImpl hY, toNNRealInProof_9⟩
    · obtain ⟨Z, hZImpl, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := f3Impl Z hZImpl Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem uniformBounds_141 : UniformBounds.GeneralPositionUniformCondition_2 := by
  intro comp aevalIdentity μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := adjoinEqTop μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (aevalIdentity k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end UniformBounds.DerivativeMonomialSuccGenTheory
