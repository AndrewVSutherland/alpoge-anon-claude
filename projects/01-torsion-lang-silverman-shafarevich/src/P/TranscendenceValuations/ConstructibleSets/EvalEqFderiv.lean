import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.CurvePlaces.IdealMvPolynomial
import P.TranscendenceValuations.CurvePlaces.Gen

set_option autoImplicit false
noncomputable section
namespace UniformPoints.SubsetAdjoinRangeSubsetIffTheory
open MvPolynomial IntermediateField DynamicalSetting Set
open UniformBounds.GeneralPosition (CutOutInWeight points)
open UniformBounds.DerivativeMonomialSuccGenTheory (idealMvPolynomial_28 evalIff_22 isPrimeInProof_5 heightLeN zSubsetX univInProof_2 encardBound_3)
variable {k : Type} [Field k] {N : ℕ}

theorem subMembership {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : GenElimCondition δ k K) : GenElimCondition δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem mvPolynomialIdentity_6 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (h6Impl : GenElimCondition δ' k W) : DominatesImpl δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, h6Impl⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem mvPolynomialEqAdjoin {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : DominatesImpl δ X) : DominatesImpl δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, h6Impl⟩ := c
  exact mvPolynomialIdentity_6 h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (subMembership h h6Impl)

theorem adjoinEqTop {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ CutOutInWeight e Z ∧ (D e Z → ValFrameCondition (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight δ X → (∀ Z, Irred X Z → (N : ℕ∞) < (idealMvPolynomial_28 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ points K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ CutOutInWeight e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z hZImpl => hZImpl.elim⟩
    obtain ⟨Z, hZImpl, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z hZImpl).1).not_ge ?_).elim
    simpa using heightLeN (h3 Z hZImpl).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ points K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ CutOutInWeight e Y ∧ ¬ D e Y := fun Z hZImpl => by
      obtain ⟨iZ, e, e1, e2, matrixInProof_81, t⟩ := powMemAddSubmonoid Z hZImpl
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, p3Impl⟩ := t q
        obtain ⟨𝒴, y1Impl, y2, hRLeY⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := matrixInProof_81
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := isPrimeInProof_5 iZ
            have := isPrimeInProof_5 iY
            have lt : idealMvPolynomial_28 Z < idealMvPolynomial_28 Y := ⟨fun A hA => evalIff_22.2 fun y hy => evalIff_22.1 hA y (zSubsetX iY hy).1,
              fun le => p2 (evalIff_22.1 (le (evalIff_22.2 fun y hy => (zSubsetX iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, y1Impl, fun y hy => y2 ⟨⟨hy.1, p3Impl y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, heImpl, ratFunc_6, oneLeMulOfOneLeOfOneLe⟩ := hRLeY Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, heImpl, ratFunc_6, oneLeMulOfOneLeOfOneLe⟩
        obtain ⟨T, -, hT⟩ := ratFunc_6
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨zSubsetX iZ (zSubsetX iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, matrixInProof_81, q⟩
    choose! f f1 f2 f3Impl using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encardBound_3 (finite_of_encard_le_coe z1Impl) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' z1Impl le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, hZImpl, subringInProof_101⟩ := z2Impl.ge hx.1
      obtain ⟨Y, hY, toNNRealInProof_9⟩ := f2 Z hZImpl ⟨subringInProof_101, hx.2⟩
      exact ⟨Y, mem_biUnion hZImpl hY, toNNRealInProof_9⟩
    · obtain ⟨Z, hZImpl, hY⟩ := mem_iUnion₂.1 hY
      exact f3Impl Z hZImpl Y hY

theorem computableGtPow_5 {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem valEqSum (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) (cmp : UniformPoints.IntermediateFieldGeneralType) (aevalIdentity : UniformImpl) {μ : ℕ → ℕ} (twoInProof : Computable μ) : UniformlyImpl fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ CutOutInWeight e Z ∧ ¬ DominatesImpl (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := aevalIdentity
  have c1 : Computable fun δ => δ + c δ := ((matrixInProof_23 id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((matrixInProof_23 _ fun δ => μ (δ + c δ)).2 c1 (twoInProof.comp c1)).1
  have c3Impl : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((matrixInProof_23 _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, c3Impl, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((matrixInProof_23 (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (computableGtPow_5 cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X mvPolynomialBound_4 => ?_⟩
  obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := adjoinEqTop (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => DominatesImpl (μ e) Z) (K := (K : Set k)) (fun δ d Y ratFunc_6 => by
    obtain ⟨𝒴, y1Impl, y2, hRLeY⟩ := hc δ k N (l.trans d) Y ratFunc_6
    refine ⟨𝒴, y1Impl.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(hRLeY Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      univInProof_2 (by omega) (hRLeY Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (univInProof_2 (by omega) (hRLeY Z m).2) (mvPolynomialEqAdjoin (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X mvPolynomialBound_4 fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, z1Impl, z2Impl, fun Z m => ⟨(powMemAddSubmonoid Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, e3Impl⟩ := (powMemAddSubmonoid Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), e3Impl⟩

theorem evalEqFderiv (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) : UniformPoints.SubringCharZeroCondition := by
  intro cmp aevalIdentity
  refine ⟨fun μ twoInProof => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := valEqSum matrixInProof_23 cmp aevalIdentity twoInProof
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X mvPolynomialBound_4 => ?_⟩
    obtain ⟨𝒵, z1Impl, z2Impl, powMemAddSubmonoid⟩ := h k σ N l t ht K hK X mvPolynomialBound_4
    exact ⟨𝒵, z1Impl, z2Impl, fun Z m => ⟨(powMemAddSubmonoid Z m).1, (powMemAddSubmonoid Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := valEqSum matrixInProof_23 cmp aevalIdentity Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X mvPolynomialBound_4 hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X mvPolynomialBound_4
  refine (UniformBounds.PointwiseCEqAlgebraMapTheory.logLeFinrank 𝒵 _ hu fun Z hZImpl => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z hZImpl
  obtain ⟨L, _, _, ξ, hξ⟩ := UniformBounds.PointwiseCEqAlgebraMapTheory.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (mvPolynomialIdentity_6 (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (subMembership e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (zSubsetX iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end UniformPoints.SubsetAdjoinRangeSubsetIffTheory
