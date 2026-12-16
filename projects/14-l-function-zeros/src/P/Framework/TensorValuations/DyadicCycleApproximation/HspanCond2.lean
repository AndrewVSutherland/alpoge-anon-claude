module

public import P.Framework.TensorValuations.DyadicCycleApproximation.ElimExpCondition
public import P.Framework.TensorValuations.LiouvilleFlats.ExpLen
public import P.Framework.TensorValuations.DyadicCycleApproximation.HspanCond
public import P.Framework.TensorValuations.LiouvilleFlats.EuclideanSpaceSingle
import P.Framework.TensorValuations.DyadicCycleApproximation.LogIdentityLogCondition

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace ForAllDataTranscendentalCondition
open DyadicCycleBound GridTensorNetworks

private theorem logLePolynomial {P : Type} (F : TensorValuation P) {κ : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (y : mvPolynomialMatrix κ → P) {l : ℝ} (hy : ∀ i j, F.d (y (i, true, j)) (y (i, false, j)) = l) :
    2 * κ * (l * Real.log (Fintype.card Q)) ≤ F.val (labelledTensor (evalIdentity_9 κ Q) y) := by
  have h := F.finrankBound (MaxCondition.sub'
    (S := logIdentity (fun (e : Fin 2 × Fin κ) (b : Bool) => ((e.1, !b, e.2) : mvPolynomialMatrix κ)) fun _ => Q)
    (T := evalIdentity_9 κ Q) (fun v z => z (v.1, v.2.2))
    fun x => by simp [logIdentity, evalIdentity_9, Prod.forall]).finrankBound y
  rw [F.logIdentity] at h
  simpa [hy, Fintype.card_prod, mul_assoc] using h

theorem notPosHdiam (h : ¬ DyadicCycleLowerBound) : ¬ FlatCondition_2 memConst := by
  rintro ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 100 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = 12000 := ⟨_, rfl⟩
  obtain ⟨Λ, _, _, pos, hm, hinj, hlen, hdiam, hcoImpl⟩ := loadBound κ
  have hNeInProof : hm (0, true, ⟨0, by omega⟩) ≠ hm (0, false, ⟨0, by omega⟩) := fun he => by
    simpa [he, hκ] using hlen 0 ⟨0, by omega⟩
  haveI : Nontrivial Λ := ⟨⟨_, _, hNeInProof⟩⟩
  set G := F.toTensorValuation.comapSubmodule pos
  have hd : ∀ p q, G.d p q = dist (pos p) (pos q) := fun p q => by simp [G, F.d_eq_dist]
  set c := 4 * (κ : ℝ) + 8 + G.g (id : Λ → Λ) * Real.log #(univ : Finset Λ).offDiag
  obtain ⟨u, ⟨L, J, hJ0Impl, hJImpl, hS, hL⟩, hu, hcu⟩ :=
    ((subLeRexp h (δ := 1 / 100) (by norm_num) 1100).and
      ((eventually_ge_atTop 300).and (eventually_ge_atTop ⌈10 * c⌉₊))).exists
  obtain ⟨H, expInProof_149, hH⟩ := logIdentityIdentity hJ0Impl L hS
  have hT := OffDiagOneLtTwoTheory.pushEvalIdentity (β := β) hinj (by omega) hcoImpl hu hJ0Impl hJImpl expInProof_149 hH hL (by
    rw [hκ, hβ]; have := Real.log_two_lt_d9; push_cast; nlinarith)
  have hE : (univ : Finset Λ).offDiag.Nonempty := ⟨(_, _), by simpa using hNeInProof⟩
  have key := TensorValuation.distLeAdd.le' (hF.comapSubmodule pos) (integralExpLen.finrankEqSubmodule β) (valueNeZero_8 (expLenNeZero hE) β)
    hT id
  rw [TensorValuation.push', TensorValuation.pow] at key
  have lo := logLePolynomial G (Q := Fin (2 ^ u)) hm (l := κ) fun i j => by rw [hd, hlen]
  have hi := G.polynomialExpLen (E := (univ : Finset Λ).offDiag) (len := fun e => dist (pos e.1) (pos e.2))
    (ρ := u) u.cast_nonneg (L := 4 * κ + 8) (by positivity) fun e he =>
      ⟨dist_pos.2 (hinj.ne (mem_offDiag.1 he).2.2), hdiam _ _, (hd _ _).le⟩
  have hc : 10 * c ≤ u := (Nat.le_ceil _).trans (by exact_mod_cast hcu)
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Function.id_comp] at lo key
  have := Real.log_two_gt_d9
  have hNNRealIdentity_3 : (κ : ℝ) = 100 := by exact_mod_cast hκ
  rw [hNNRealIdentity_3] at lo hi
  rw [show (β : ℝ) = 12000 by exact_mod_cast hβ] at key
  nlinarith

theorem notMaxConditionMemConst (h : ¬ DyadicCycleLowerBound) : ¬ MaxCondition_2 memConst := fun hn => notPosHdiam h hn.finsuppEqAdd

theorem permCondition (h : ¬ DyadicCycleLowerBound) : PermCondition_2 := logLogPos_5 (notMaxConditionMemConst h)

theorem hspanCond_2 (h : ¬ DyadicCycleLowerBound) : SubmoduleSpanCondition_8 := hspanCond (notMaxConditionMemConst h)

end ForAllDataTranscendentalCondition

end ArithmeticProofFramework
