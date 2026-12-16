module

public import P.Framework.TensorValuations.LiouvilleFlats.Restrict
import P.Framework.TensorValuations.LiouvilleFlats.Liouville

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

def flatInProof_8 : Set Flat := {G | G.MemUnivCondition ∧ G.IsPositivelyHomogeneous}

theorem integralBound_3 (F : Flat) (hF : F ∈ flatInProof_8) (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : weierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanSpaceSingle l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabelledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.logCard_3 ≤ N →
        (∀ G ∈ flatInProof_8, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates (Fin w))) (tensorKroneckerProduct (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (labelledTensor b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : LabelledTensor EuclideanPlane := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, i1Impl, i2Impl, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.integralBound_5 F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, i1Impl, i2Impl, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN hxNImpl hvImpl =>
    h5 x N v hx hx0 hy hN hxNImpl fun G hG hG' subgroupInProof_125 => hvImpl G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact subgroupInProof_125 i.succ

theorem mulLeS (F : Flat) (hF : F ∈ flatInProof_8) (L : List (LabelledTensor EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : LabelledTensor EuclideanPlane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCard_3 ≤ N →
      (∀ G ∈ flatInProof_8, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.AtTopExpCondition x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hLamBound_3, hB, h⟩ :=
    integralBound_3 F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN hxNImpl hvImpl ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, hStepEqLeISup, hwB, hvalImpl⟩ := h x N v hx hx0 hy hN hxNImpl hvImpl
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have hIntegral : (1 : ℝ) ≤ ϱ := by exact_mod_cast hLamBound_3
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have matrixCondition_96 : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := hxNImpl
    nlinarith [mul_le_mul_of_nonneg_left matrixCondition_96
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY hStepEqLeISup (by simpa using hwB) ?_
    (((ha.move hxNImpl (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.d_eq_dist _ _).trans_le
      (hπ _ (hy u))).push _).finrankEqSubmodule (hx.push _) hLamBound_3 hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hIntegral hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left hIntegral
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem FlatCondition_2.flatCondition (h : FlatConditionMemUnivCondition) : Nonempty LiouvilleFlatCertificate := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, monicInProof_33⟩ := F₀.idealIdentity_6
  have hK : IsClosed flatInProof_8 := (isClosedFlat MemConstMaxMaxData.memUniv).inter isClosedFlat_2
  obtain ⟨F, hF, hminImpl⟩ := gEqF hK ⟨G, monicInProof_33 _ hF₀, hG⟩
  refine ⟨⟨flatInProof_8, hK, fun G hG => hG.2, F, hF, hminImpl, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := mulLeS F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN hxNImpl hS hvImpl ha => ?_⟩
  obtain ⟨A, hAN, hA, hZImpl⟩ := LabelledTensor.SupportBoxLogCardLE.algebraicClosureLePow (T := x.T) (y := x.y) hxNImpl
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (labelledTensor (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [LabelledTensor.logCard_3] using hAN)
    (fun G hG hl => (hvImpl G hG hl).trans_eq (G.toTensorValuation.congr hZImpl x.y))
    ((ha.maxInProof_46 hx hS (half_pos hκ)).restrictImpl A)
  nlinarith

end ArithmeticProofFramework
