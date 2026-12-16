module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.SumEqPrimes
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace ArtinLSeries.NodeInterpolation.AddConsReplicateTheory

open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.BinaryForms.ComapEqTruncTheory

section General

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def supportMonomialData_11 (D : BinaryForms.Data M k) (v : Fin k) : BinaryForms.Data M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  pairwise_point_ne := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem comapSubmoduleIdentity_94 (D : BinaryForms.Data M k) (v : Fin k) (N : ℕ) :
    (supportMonomialData_11 D v).sections N = (mulEqPrime (D.z v) (D.R v)).comap (matrixInProof_66 (D.g v) (2 * D.R v) N) := by
  rw [Data.comapSubmoduleIdentity_11]
  show (⨅ _ : Fin 1, (mulEqPrime (D.z v) (D.R v)).comap (matrixInProof_66 (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem leIInfIInfLeLe (D : BinaryForms.Data M k) (v : Fin k) (N : ℕ) : D.sections N ≤ (supportMonomialData_11 D v).sections N :=
  le_iInf fun _ => iInf_le _ v

theorem matrixLinearCombination (D : BinaryForms.Data M k) {v w : Fin k} (h : w ≠ v) :
    (supportMonomialData_11 D v).subalgebraMvPolynomial (D.g w 0 1, -D.g w 0 0) := by
  have hNeInProof : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.pairwise_point_ne (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => hNeInProof ?_, fun _ => hNeInProof⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem multisetIdentity_6 (D : BinaryForms.Data M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((supportMonomialData_11 D v).sections (n + Multiset.card r)).comap (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd D r) n (n + Multiset.card r)) =
      (supportMonomialData_11 D v).sections n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [ZeroFreeHalfPlane.matrixMatrixProd, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, oneIdentity_11]
    exact SubmoduleSystem.Sub.comapIffValuation_4 _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have aevalEqEvalEval : ZeroFreeHalfPlane.matrixMatrixProd D (w ::ₘ r) = rowPolynomial (D.g w) 0 * ZeroFreeHalfPlane.matrixMatrixProd D r := by
      simp only [ZeroFreeHalfPlane.matrixMatrixProd, Multiset.map_cons, Multiset.prod_cons]
    have hmul : polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        linearMulMatrix (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd D r) n (n + Multiset.card r) := by
      rw [matrixIdentity_30, eIdentity_2 _ (by have := ZeroFreeHalfPlane.natDegreeLeMultiset D r; omega), aevalEqEvalEval]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← SubmoduleSystem.Sub.comapEqV,
      (supportMonomialData_11 D v).comapSubmoduleIdentity_5 (matrixLinearCombination D hw), ih']

theorem addBound_543 (D : BinaryForms.Data M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : ZeroFreeHalfPlane.subInProof_77 D e m N ≤ ZeroFreeHalfPlane.subInProof_77 D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (ZeroFreeHalfPlane.submoduleSystemSubLe_2 D (by rw [Multiset.card_add]; omega) w)

theorem addEqMultiset (D : BinaryForms.Data M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    ZeroFreeHalfPlane.subInProof_77 D e (a + b) n =
      (ZeroFreeHalfPlane.subInProof_77 D e a (n + Multiset.card b)).comap (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd D b) n (n + Multiset.card b)) := by
  have hP : ZeroFreeHalfPlane.matrixMatrixProd D (a + b) = ZeroFreeHalfPlane.matrixMatrixProd D a * ZeroFreeHalfPlane.matrixMatrixProd D b := by
    simp only [ZeroFreeHalfPlane.matrixMatrixProd, Multiset.map_add, Multiset.prod_add]
  rw [ZeroFreeHalfPlane.subInProof_77, ZeroFreeHalfPlane.subInProof_77, SubmoduleSystem.Sub.comapEqV,
    eIdentity_2 _ (by have := ZeroFreeHalfPlane.natDegreeLeMultiset D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem multisetIdentity_3 (D : BinaryForms.Data M k) {e : ℕ} (he : e ≤ 2 * D.sumR + 1) (N : ℕ) :
    ZeroFreeHalfPlane.subInProof_77 D e (ZeroFreeHalfPlane.multisetInProof D) N = D.saturatedHullFamily e N := by
  have hcard : Multiset.card (ZeroFreeHalfPlane.multisetInProof D) = 2 * D.sumR := by
    rw [ZeroFreeHalfPlane.multisetInProof, Multiset.card_bind, BinaryForms.Data.sumR, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have hprodImpl : ZeroFreeHalfPlane.matrixMatrixProd D (ZeroFreeHalfPlane.multisetInProof D) = D.vanishingPoly := by
    simp [ZeroFreeHalfPlane.matrixMatrixProd, ZeroFreeHalfPlane.multisetInProof, Multiset.map_bind, Multiset.prod_bind, BinaryForms.Data.vanishingPoly,
      Finset.prod_eq_multiset_prod]
  simp only [ZeroFreeHalfPlane.subInProof_77, hprodImpl, BinaryForms.Data.saturatedHullFamily, min_eq_left he]
  rw [hcard]

theorem valueNeZero_632 (D : BinaryForms.Data M k) (r : Multiset (Fin k)) : ZeroFreeHalfPlane.matrixMatrixProd D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply AntiSumRangeSuccTheory.valueNeZero_82 D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [rowPolynomial] at h1 h2
  simp [h1, h2]

theorem matrixIdentity_873 (D : BinaryForms.Data M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    FiniteMassSubmoduleSystem.rank (A.map (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd D r) n (n + Multiset.card r))) = FiniteMassSubmoduleSystem.rank A := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd D r) n (n + Multiset.card r)) A,
    submoduleSystemSub_5 (valueNeZero_632 D r) n _ (ZeroFreeHalfPlane.natDegreeLeMultiset D r), inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot,
    add_zero]

variable [Infinite K]

theorem supportMonomialIdentity_6 (D : BinaryForms.Data M k) {e : ℕ} (he : e ≤ 2 * D.sumR) {m : Multiset (Fin k)}
    (hm : m ≤ ZeroFreeHalfPlane.multisetInProof D) {p : K × K} (hp : D.subalgebraMvPolynomial p) {N : ℕ} (hN : e ≤ N) :
    (ZeroFreeHalfPlane.subInProof_77 D e m N).map (monomialRow p N) = (D.sections e).map (monomialRow p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : ZeroFreeHalfPlane.subInProof_77 D e m N ≤ D.saturatedHullFamily e N := by
      have := addBound_543 D (e := e) (N := N) (m := m) (by omega) (ZeroFreeHalfPlane.multisetInProof D - m)
      rwa [add_tsub_cancel_of_le hm, multisetIdentity_3 D (by omega)] at this
    refine (SubmoduleSystem.Sub.monoIdentity _ h1).trans ?_
    rw [← D.isSaturatedIdentity_2 e hp]
    exact le_iSup (fun e' => ((D.saturatedHull e).b e').map (monomialRow p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := addBound_543 D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, ZeroFreeHalfPlane.multisetMapZeroEq] at h0
      exact SubmoduleSystem.Sub.monoIdentity _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← SubmoduleSystem.Sub.smulMemMapSmulEq (isUnit_iff_ne_zero.2 hαβ), ← ValCastSuccValSuccTheory.addIdentity_258, ← SubmoduleSystem.Sub.hIdentity]
      exact SubmoduleSystem.Sub.monoIdentity _ (ZeroFreeHalfPlane.matrixLeAdd D (by omega) α β)

theorem addEqMatrixZMod_5 (D : BinaryForms.Data M k) {e : ℕ} (he : e ≤ 2 * D.sumR) {m : Multiset (Fin k)}
    (hm : m ≤ ZeroFreeHalfPlane.multisetInProof D) {N : ℕ} (hN : e ≤ N) :
    FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 D e m (N + 1)) = FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 D e m N) + D.matrixZMod e := by
  obtain ⟨p, hp⟩ := AntiSumRangeSuccTheory.evalNeZero_10 D
  have hq : D.subalgebraMvPolynomial (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [BinaryForms.Data.natDegreeNeEval] at h ⊢
      linear_combination -h
  have hC : (ZeroFreeHalfPlane.subInProof_77 D e m (N + 1)).comap (linearMulMatrix p.2 (-p.1) N) = ZeroFreeHalfPlane.subInProof_77 D e m N :=
    ZeroFreeHalfPlane.comapSubmoduleIdentity_25 D (α := p.2) (β := -p.1) hq (by omega)
  have hNeInProof : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have hkerImpl : ZeroFreeHalfPlane.subInProof_77 D e m (N + 1) ⊓ SubmoduleSystem.Sub.comap (monomialRow p (N + 1)) ⊥ =
      (ZeroFreeHalfPlane.subInProof_77 D e m N).map (linearMulMatrix p.2 (-p.1) N) := by
    rw [submoduleSystemSub_2 hp.1 N, inf_comm, ← SubmoduleSystem.Sub.comapSubmoduleEqSub, hC]
  have hinj : FiniteMassSubmoduleSystem.rank ((ZeroFreeHalfPlane.subInProof_77 D e m N).map (linearMulMatrix p.2 (-p.1) N)) = FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 D e m N) := by
    rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (linearMulMatrix p.2 (-p.1) N) (ZeroFreeHalfPlane.subInProof_77 D e m N), ValCastSuccValSuccTheory.comapSubmoduleEqBot_3 hNeInProof N,
      inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (monomialRow p (N + 1)) (ZeroFreeHalfPlane.subInProof_77 D e m (N + 1)), hkerImpl, hinj,
    supportMonomialIdentity_6 D he hm hp (by omega), D.matrixZModIdentity_5 hp e]
  ring

theorem matrixZModIdentity_60 (D : BinaryForms.Data M k) {e : ℕ} (he : e ≤ 2 * D.sumR) {m : Multiset (Fin k)}
    (hm : m ≤ ZeroFreeHalfPlane.multisetInProof D) {N : ℕ} (hN : e ≤ N) :
    FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 D e m N) = FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 D e m e) + (N - e : ℕ) * D.matrixZMod e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [addEqMatrixZMod_5 D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end General

open ArithmeticProofFramework.ArithmeticGaussianGeometry

theorem isSaturatedLeMultiset {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.sumR) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ ZeroFreeHalfPlane.multisetInProof E.toData) :
    (E.R v : ℝ) * (E.saturatedHull e).rank - (E.saturatedHull e).matrixLimUnder (E.g v) (E.z v) (E.R v) ≤
      FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e (m + Multiset.replicate (2 * E.R v) v) e) -
        FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set sumMemSubmodule_2 := ZeroFreeHalfPlane.multisetInProof E.toData - m' with hrestImpl
  have hsum : m' + sumMemSubmodule_2 = ZeroFreeHalfPlane.multisetInProof E.toData := add_tsub_cancel_of_le hm
  have hmn : m ≤ ZeroFreeHalfPlane.multisetInProof E.toData := le_trans (Multiset.le_add_right m _) hm
  have hcnt : Multiset.count v (ZeroFreeHalfPlane.multisetInProof E.toData) = 2 * E.R v := by
    rw [ZeroFreeHalfPlane.multisetInProof, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have hMultisetIdentity : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have hVrEqExp : ∀ w ∈ sumMemSubmodule_2, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [hrestImpl, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m' N) - FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m N) =
      FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m' e) - FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m e) := by
    intro N hN
    rw [matrixZModIdentity_60 E.toData he hm hN, matrixZModIdentity_60 E.toData he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card sumMemSubmodule_2 →
      FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).b n) - FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).b n ⊓
          (mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) n)) ≤
        FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m' e) - FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m e) := by
    intro n hn
    change FiniteMassSubmoduleSystem.rank (E.saturatedHullFamily e n) - FiniteMassSubmoduleSystem.rank (E.saturatedHullFamily e n ⊓
      (mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) n)) ≤ _
    have hF : ZeroFreeHalfPlane.subInProof_77 E.toData e m (n + Multiset.card sumMemSubmodule_2) ≤
        (mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) (n + Multiset.card sumMemSubmodule_2)) := by
      calc ZeroFreeHalfPlane.subInProof_77 E.toData e m (n + Multiset.card sumMemSubmodule_2)
          ≤ ((supportMonomialData_11 E.toData v).sections (n + Multiset.card sumMemSubmodule_2 + Multiset.card m)).comap
              (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd E.toData m) (n + Multiset.card sumMemSubmodule_2)
                (n + Multiset.card sumMemSubmodule_2 + Multiset.card m)) :=
            SubmoduleSystem.Sub.monotoneSetoid _ ((E.famLe (by omega)).trans (leIInfIInfLeLe E.toData v _))
        _ = _ := by rw [multisetIdentity_6 E.toData v m hvm, comapSubmoduleIdentity_94]
    have logHeightInProof_9 : ZeroFreeHalfPlane.subInProof_77 E.toData e m (n + Multiset.card sumMemSubmodule_2) ≤
        ZeroFreeHalfPlane.subInProof_77 E.toData e m' (n + Multiset.card sumMemSubmodule_2) := addBound_543 E.toData (by omega) _
    have hH : E.saturatedHullFamily e n = (ZeroFreeHalfPlane.subInProof_77 E.toData e m' (n + Multiset.card sumMemSubmodule_2)).comap
        (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd E.toData sumMemSubmodule_2) n (n + Multiset.card sumMemSubmodule_2)) := by
      rw [← multisetIdentity_3 E.toData (by omega) n, ← hsum, addEqMultiset]
    have hY : (E.saturatedHullFamily e n).map (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd E.toData sumMemSubmodule_2) n (n + Multiset.card sumMemSubmodule_2)) ≤
        ZeroFreeHalfPlane.subInProof_77 E.toData e m' (n + Multiset.card sumMemSubmodule_2) := by
      rw [hH]
      exact SubmoduleSystem.Sub.comapSubmoduleLeB _ _
    have hClosedBallMembership_2 : (E.saturatedHullFamily e n).map (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd E.toData sumMemSubmodule_2) n (n + Multiset.card sumMemSubmodule_2)) ⊓
          (mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) (n + Multiset.card sumMemSubmodule_2)) =
        (E.saturatedHullFamily e n ⊓ (mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) n)).map
          (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd E.toData sumMemSubmodule_2) n (n + Multiset.card sumMemSubmodule_2)) := by
      rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, ← comapSubmoduleIdentity_94, ← comapSubmoduleIdentity_94, multisetIdentity_6 E.toData v sumMemSubmodule_2 hVrEqExp n]
    have hFamGt_2 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (ZeroFreeHalfPlane.subInProof_77 E.toData e m' (n + Multiset.card sumMemSubmodule_2))
      ((mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) (n + Multiset.card sumMemSubmodule_2)))
    have hAddIdentityIdentity_14 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf
      ((E.saturatedHullFamily e n).map (polyMulMatrix (ZeroFreeHalfPlane.matrixMatrixProd E.toData sumMemSubmodule_2) n (n + Multiset.card sumMemSubmodule_2)))
      ((mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) (n + Multiset.card sumMemSubmodule_2)))
    have hsup := FiniteMassSubmoduleSystem.strictMono_rank.monotone (sup_le_sup_right hY
      ((mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) (n + Multiset.card sumMemSubmodule_2))))
    have hinf := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_inf logHeightInProof_9 hF)
    rw [hClosedBallMembership_2, matrixIdentity_873, matrixIdentity_873] at hAddIdentityIdentity_14
    have hc := hconst (n + Multiset.card sumMemSubmodule_2) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.saturatedHull e).tendstoGt_5 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => mulEqPrime (E.z v) (E.R v))
  have T2Impl := (E.saturatedHull e).tendstoGt_5 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 T2Impl
  simp only [Fin.sum_univ_one, iInf_const, SubmoduleSystem.Sub.subEqTop_2, inf_top_eq] at T1 T2Impl
  have hlim := le_of_tendsto (T2Impl.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).b (n + 2 * E.R v)) - FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).b n) -
      (FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).b (n + 2 * E.R v) ⊓
        (mulEqPrime (E.z v) (E.R v)).comap (matrixInProof_66 (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).b n)) ≤
        FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m' e) - FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.subInProof_77 E.toData e m e)
    linarith⟩)
  have hJImpl := (E.saturatedHull e).mulIdentity_17 hg (2 * E.R v)
  unfold SaturatedFamily.matrixLimUnder
  push_cast at hJImpl
  linarith

end ArtinLSeries.NodeInterpolation.AddConsReplicateTheory

