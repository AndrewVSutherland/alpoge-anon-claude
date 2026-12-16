import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge
namespace E7
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def valuationLePow (N : S → ℝ) : Submodule ℂ (Module.End ℂ S) where
  carrier := {X | ∃ C, ∀ u, ‖X u‖ ≤ C * N u}
  add_mem' := fun ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun u => (norm_add_le _ _).trans ((add_le_add (h u) (h' u)).trans_eq (add_mul _ _ _).symm)⟩
  zero_mem' := ⟨0, fun u => by simp⟩
  smul_mem' := fun a X ⟨C, h⟩ => ⟨‖a‖ * C, fun u => (norm_smul a (X u)).trans_le
    ((mul_le_mul_of_nonneg_left (h u) (norm_nonneg a)).trans_eq (mul_assoc _ _ _).symm)⟩
theorem nontrivialTensorProduct {G : Set (Module.End ℂ S)} (a : Module.End ℂ S) (h : ∀ X ∈ G, a * X - X * a ∈ Submodule.span ℂ G) :
    ∀ X ∈ Submodule.span ℂ G, a * X - X * a ∈ Submodule.span ℂ G :=
  Submodule.span_le (p := (Submodule.span ℂ G).comap (LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a)) |>.2 h
theorem normBoundInProof_163 {x y : S} {b : ℝ} (e : ‖x‖ * ‖x‖ = ‖y‖ * ‖y‖ + b * b) : ‖y‖ ≤ ‖x‖ :=
  (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ((le_add_of_nonneg_right (mul_self_nonneg b)).trans_eq e.symm)
theorem evalDistinctEqComapSubmodule {D D' X : Module.End ℂ S} (a : InrInlCondition_2 D D') (sq : D * D = 0) (h : X ∈ valuationLePow (valuationLeOne D D')) : ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖(D + D') u‖) := by
  obtain ⟨C, h⟩ := h
  refine ⟨|C| * 2, fun u => (h u).trans ?_⟩
  have z : ⟪D u, D' u⟫_ℂ = 0 := by rw [← a, ← Module.End.mul_apply, sq, LinearMap.zero_apply, inner_zero_left]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
  have h1 : ‖D u‖ ≤ ‖D u + D' u‖ := normBoundInProof_163 e
  have h2 : ‖D' u‖ ≤ ‖D u + D' u‖ := normBoundInProof_163 (e.trans (add_comm _ _))
  have n := norm_nonneg u
  rw [mul_assoc, LinearMap.add_apply]
  exact mul_le_mul (le_abs_self C) (by unfold valuationLeOne; linarith) (by unfold valuationLeOne; positivity) (abs_nonneg C)
end E7

open E7 in
theorem haveICompleteSpaceMap : ModelCondition → AddSubmonoidCondition → NormedAddCommGroupInnerProduct_20 → NormedAddCommGroupInnerProduct_9 → AddSubmonoidIsHomogeneousCondition_5 := by
  intro la isNonarchimedeanFactorial ga fr n S _ _ M d F d2 hF ⟨b1Impl, b2Impl⟩
  have L := la n S M
  have K := isNonarchimedeanFactorial n S M F
  let G : Set (Module.End ℂ S) := {X | (∃ g : addSubmonoidInProof n, (∃ k ≤ d - 1, g.IsHomogeneous k) ∧ (X = M.m g ∨ X = M.m' g)) ∨ ∃ i, X = M.c i ∨ X = M.c' i}
  let Y := Submodule.span ℂ G
  have algebraMapAddApply : ∀ {g : addSubmonoidInProof n} {k}, k ≤ d - 1 → g.IsHomogeneous k → M.m g ∈ Y ∧ M.m' g ∈ Y := fun l h =>
    ⟨Submodule.subset_span (.inl ⟨_, ⟨_, l, h⟩, .inl rfl⟩), Submodule.subset_span (.inl ⟨_, ⟨_, l, h⟩, .inr rfl⟩)⟩
  have pointSubmodule_2 : ∀ i, M.c i ∈ Y ∧ M.c' i ∈ Y := fun i => ⟨Submodule.subset_span (.inr ⟨i, .inl rfl⟩), Submodule.subset_span (.inr ⟨i, .inr rfl⟩)⟩
  have yp : ∀ i, M.p i ∈ Y ∧ M.p' i ∈ Y := fun i => ⟨Y.smul_mem _ (Y.sub_mem (pointSubmodule_2 _).1 (pointSubmodule_2 _).2), Y.smul_mem _ (Y.sub_mem (pointSubmodule_2 _).2 (pointSubmodule_2 _).1)⟩
  have y0Impl : ∀ {a X : Module.End ℂ S}, Commute a X → a * X - X * a ∈ Y := fun h => by rw [h.eq, sub_self]; exact Y.zero_mem
  have dimForAllData : ∀ {a X : Module.End ℂ S}, X * a - a * X ∈ Y → a * X - X * a ∈ Y := fun h => by rw [← neg_sub]; exact Y.neg_mem h
  have y1Impl : ∀ i j, M.c i * M.c' j - M.c' j * M.c i ∈ Y := fun i j => by
    rw [M.alg.hMulIdentity_5]
    split_ifs
    · exact map_one M.m ▸ (algebraMapAddApply (Nat.zero_le _) (isHomogeneous_one _ _)).1
    · exact Y.zero_mem
  have subIffAsIdeal : ∀ i, ∀ X ∈ G, M.c i * X - X * M.c i ∈ Y ∧ M.c' i * X - X * M.c' i ∈ Y := by
    rintro i X (⟨g, ⟨k, l, h⟩, e⟩ | ⟨j, rfl | rfl⟩)
    · have q := fun i => algebraMapAddApply ((Nat.sub_le k 1).trans l) (h.pderiv (i := i))
      rcases i with i | i <;> rcases e with rfl | rfl
      · exact ⟨(L.cm i g).1 ▸ (q i).1, y0Impl (L.cm i g).2.2.1⟩
      · exact ⟨y0Impl (L.valuationBound_23 i g).2.1, dimForAllData ((L.valuationBound_23 i g).2.2.2 ▸ (q i).2)⟩
      · exact ⟨y0Impl (L.cm i g).2.1, dimForAllData ((L.cm i g).2.2.2 ▸ (q i).1)⟩
      · exact ⟨(L.valuationBound_23 i g).1 ▸ (q i).2, y0Impl (L.valuationBound_23 i g).2.2.1⟩
    · exact ⟨y0Impl (M.alg.comm i j), dimForAllData (y1Impl j i)⟩
    · exact ⟨y1Impl i j, y0Impl (M.alg.comm' i j)⟩
  let W := valuationLePow (valuationLeOne (M.D F) (M.D' F))
  have weightInProof : ∀ {g : addSubmonoidInProof n} {k}, k ≤ d - 1 → g.IsHomogeneous k → M.m g ∈ W ∧ M.m' g ∈ W := fun l h =>
    ⟨b1Impl _ (h.totalDegree_le.trans l), (b1Impl _ (h.totalDegree_le.trans l)).imp fun _ q u => (L.univSup_3 _ u).trans_le (q u)⟩
  have wp : ∀ i, M.p i ∈ W ∧ M.p' i ∈ W := fun i => ⟨b2Impl i, (b2Impl i).imp fun _ q u => (L.expLenTagIdentity _ u).trans_le (q u)⟩
  have expSymPowerSeries : Y ≤ W := Submodule.span_le.2 (by
    rintro X (⟨g, ⟨k, l, h⟩, rfl | rfl⟩ | ⟨j, e⟩)
    · exact (weightInProof l h).1
    · exact (weightInProof l h).2
    have q := fun i => weightInProof (show 1 ≤ d - 1 by omega) (isHomogeneous_X ℂ i)
    rcases j with i | i <;> rcases e with rfl | rfl
    · rw [show M.c (.inl i) = M.p i + (1 / 2 : ℂ) • M.m' (X i) by rw [L.X', ModelInProof.p]; module]
      exact W.add_mem (wp i).1 (W.smul_mem _ (q i).2)
    · rw [show M.c' (.inl i) = M.p' i + (1 / 2 : ℂ) • M.m (X i) by rw [M.hInlIdentity_2, ModelInProof.p']; module]
      exact W.add_mem (wp i).2 (W.smul_mem _ (q i).1)
    · rw [show M.c (.inr i) = (1 / 2 : ℂ) • M.m (X i) - M.p' i by rw [M.hInlIdentity_2, ModelInProof.p']; module]
      exact W.sub_mem (W.smul_mem _ (q i).1) (wp i).2
    · rw [show M.c' (.inr i) = (1 / 2 : ℂ) • M.m' (X i) - M.p i by rw [L.X', ModelInProof.p]; module]
      exact W.sub_mem (W.smul_mem _ (q i).2) (wp i).1)
  let H : Set (Module.End ℂ S) := {Z | ∃ E X, (∀ i, Commute E (M.c i) ∧ Commute E (M.c' i)) ∧ (∀ u, ‖E u‖ ≤ ‖u‖) ∧ X ∈ Y ∧ Z = E * X}
  let B := Submodule.span ℂ H
  have be : ∀ s, ∀ X ∈ Y, M.e s * X ∈ B ∧ M.e' s * X ∈ B := fun s X h =>
    ⟨Submodule.subset_span ⟨_, _, fun i => ⟨(M.polynomialEqMvPolynomial s i).1, (M.polynomialEqMvPolynomial s i).2.1⟩, fun u => (L.enorm s u).1, h, rfl⟩,
      Submodule.subset_span ⟨_, _, fun i => (M.polynomialEqMvPolynomial s i).2.2, fun u => (L.enorm s u).2, h, rfl⟩⟩
  have cbImpl : ∀ a, (∀ E, (∀ i, Commute E (M.c i) ∧ Commute E (M.c' i)) → Commute E a) → (∀ X ∈ G, a * X - X * a ∈ Y) → ∀ Z ∈ B, a * Z - Z * a ∈ B :=
    fun a h1 h2 => nontrivialTensorProduct a (by
      rintro _ ⟨E, X, e1, e2, x, rfl⟩
      exact Submodule.subset_span ⟨E, _, e1, e2, nontrivialTensorProduct a h2 X x, by rw [← mul_assoc, ← (h1 E e1).eq, mul_sub, mul_assoc, mul_assoc]⟩)
  have logMax_2 : B ≤ W := Submodule.span_le.2 (by
    rintro _ ⟨E, X, -, e2, x, rfl⟩
    exact (expSymPowerSeries x).imp fun _ q u => (e2 _).trans (q u))
  have q := fun i => algebraMapAddApply le_rfl (hF.pderiv (i := i))
  obtain ⟨m, C, h1, h2⟩ := ga _ S M.c M.c' M.π (M.D F + M.D' F) B M.alg M.top M.commuteInProof_10
    (fun u v => by rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, K.adj, K.adj.symm, add_comm])
    (B.add_mem (B.sub_mem (B.sum_mem fun i _ => (be _ _ (q i).1).1) (B.sum_mem fun i _ => (be _ _ (yp i).2).1))
      (B.sub_mem (B.sum_mem fun i _ => (be _ _ (q i).2).2) (B.sum_mem fun i _ => (be _ _ (yp i).1).2)))
    (fun i => Submodule.subset_span ⟨1, _, fun _ => ⟨Commute.one_left _, Commute.one_left _⟩, fun _ => le_rfl, (pointSubmodule_2 i).1, (one_mul _).symm⟩)
    (fun Z z i => ⟨cbImpl _ (fun _ e => (e i).1) (fun X x => (subIffAsIdeal i X x).1) Z z, cbImpl _ (fun _ e => (e i).2) (fun X x => (subIffAsIdeal i X x).2) Z z⟩)
    fun Z z => evalDistinctEqComapSubmodule K.adj K.sq (logMax_2 z)
  exact fr S _ _ _ C K.adj K.sq (M.alg.symm m) (M.alg.idem m m le_rfl).1 (M.top.fin m) h1 h2

end SmoothHypersurfaces.Hodge
