import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.TraceHeightBounds.ComputableGt

namespace ExplicitAbelianVarieties.ThetaHeights.PairFilterLogUpdateCommData

open Finset IsLeftHeightTheory ComputableAlgebraicNumbers.affineHeightIdeal

open private computableGtBound from P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomial2

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem computableGtRange_17 {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    computableGtSum (map (computableGtRange (succImpl ht)) (computableGtSum (map (computableGtRange (succImpl (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem computableGt_252 : Computable fun x => rangeBound_4 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, erImpl⟩ : ∃ r, Computable r ∧ ∀ x, denseComputable (g x) (N x) (d x) = r x :=
    ⟨_, computableGt_65 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, polynomialEqMvPolynomial⟩ : ∃ c, Computable c ∧ ∀ x, systemInProof_4 (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := systemInProof_4) (QExpansionSystems.computableInProof.comp computableGtBound) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, eD⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, boundInProof_2 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computableGtBound_4 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (denseInProof_8 (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computableGtBound_5 he).comp .snd ((computableGt_90 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      negOneSmul (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computableGt_84 hg hN (computableGtSum (map (computableGtRange (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, eSImpl⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computableGtSum (map (h := fun x n => C x.2 n) (computableGtRange (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [rangeBound_4, erImpl, polynomialEqMvPolynomial, eD, eT, em, eSImpl]
  fun_prop

theorem computableGt_160 : Computable fun x => rangeBound_7 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, erImpl⟩ : ∃ r, Computable r ∧ ∀ x, denseComputable (g x) (N x) (d x) = r x :=
    ⟨_, computableGt_65 hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, eD⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, boundInProof_2 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computableGtBound_4 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, eSImpl⟩ : ∃ S, Computable S ∧ ∀ x, rangeBound_4 e C (g x) (N x) (d x) = S x :=
    ⟨_, computableGt_252 he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, hZImpl, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, sumInProof_2 (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, computableSum.comp (by fun_prop), fun _ => rfl⟩
  simp only [rangeBound_7, erImpl, eD, eSImpl, eZ]
  exact add (computableGtSum (map (computableGtRange (add hd (.const 1))) hD)) (add (.const 1) hZImpl)

omit he hC hN in
theorem computableGt_139 (hk : Computable k) : Computable fun x => factorialInProof_35 (g x) (k x) (d x) := by
  unfold factorialInProof_35 factorialInProof_15 factorialInProof
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem computableGt_269 (ht : Computable t) : Computable fun x => rangeRangeBound e C (d x) (t x) := by
  unfold rangeRangeBound
  refine mul (.const 2) (instFactorialMax (computableGtRange_17 (f := fun x g k =>
    (rangeBound_7 e C g (2 * factorialInProof g) (factorialInProof_35 g k (d x)) + 2) * (2 * factorialInProof g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * factorialInProof x.2.1 := by
    unfold factorialInProof
    fun_prop
  have hD := computableGt_139 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := computableGt_160 he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem computableGt_135 (ht : Computable t) : Computable fun x => rangeFactorial_7 e C (d x) (t x) := by
  unfold rangeFactorial_7
  refine computableGtRange_17 (f := fun x g k => (computableInProof_4 (factorialInProof_35 g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * factorialInProof g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * factorialInProof_35 g k (d x) + 2) *
      sumRangeBound e C g (2 * factorialInProof g) (factorialInProof_35 g k (d x))) *
    (factorialInProof_35 g k (d x) * (2 * factorialInProof g) ^ 2) + factorialInProof_35 g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * factorialInProof x.2.1 := by
    unfold factorialInProof
    fun_prop
  have hD := computableGt_139 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, mulBoundInProof_3⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      sumRangeBound e C x.2.1 (2 * factorialInProof x.2.1) (factorialInProof_35 x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, computableGt_26 (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, eSImpl⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      computableInProof_4 (factorialInProof_35 x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, computableInProof_46.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, factorialInProof_35 x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, eVImpl⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * factorialInProof x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [mulBoundInProof_3, eSImpl]
  simp only [eL, eVImpl]
  fun_prop

omit hg hN hd in
theorem computableInProof_48 : Computable₂ (hcoeffHnorm_3 e C) := by
  have hT := computableGt_269 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := computableGt_135 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, rangeRangeBound e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, rangeFactorial_7 e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => hcoeffHnorm_2 e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [hcoeffHnorm_2, eT, eL, factorialInProof_11, denseInProof]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (hcoeffHnorm_2 e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ hcoeffHnorm_3 hcoeffHnorm
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end ExplicitAbelianVarieties.ThetaHeights.PairFilterLogUpdateCommData
