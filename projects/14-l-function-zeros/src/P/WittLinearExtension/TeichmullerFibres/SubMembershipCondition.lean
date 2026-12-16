module
public import P.WittLinearExtension.TeichmullerFibres.LamMin
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.DetUpdateRowAddSmulSelfTsubAddTsubTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n r : ℕ}

def SubMembershipCondition_6 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    ArithmeticProofFramework.Ultralimits.subMembership (fun j => a (α, j)) k ≤ ArithmeticProofFramework.Ultralimits.subMembership (fun j => a (γ, j)) k

variable {ζ : ArithmeticProofFramework.Ultralimits.BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ n)}

theorem updateRowEqDet_3 (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : SubMembershipCondition_6 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → WittVectorSubfieldCarrier p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have hNeInProof : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne hNeInProof.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ hNeInProof, hd]
    · have h := hξ.mvPolynomialDvdAeval Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) hNeInProof hZImpl
        (ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem mulEqRed (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : SubMembershipCondition_6 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hT : ∀ i j, j < i → T i j = 0)
    (hTuImpl : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(hTuImpl i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(hTuImpl α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have hMemFilterIdentity_8 : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm hMemFilterIdentity_8 (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := updateRowEqDet_3 hξ hZImpl ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(hTuImpl α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have hTsubC : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [hTsubC]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) hZImpl
          (ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector (by                       rw [hfd]; exact hC)) hTuImpl
    _ = ξ Z C a := hfin

theorem rangeEqMax_7 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, rangeEqMax_7 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem subMembershipIdentity_12 {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    ArithmeticProofFramework.Ultralimits.subMembership (fun j : Fin (m + 1) => evalEqZero_2 (m + 1) c (i, j)) l = c i l := by
  have h := rangeEqMax_7 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem gamPos {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) :
    ∃ μ ∈ windowRange p, 0 < gam U μ := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have h0 : gam U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (hNeInProof μ (hUI hμ)) (by positivity)
    · simp [gam, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [weightInner] at h

theorem leDefLeRflMem_2 {a : FinSignTypeAttributeData r} (hra : CastSuccSuccCondition_3 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ windowRange p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem gamPosGam_2 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) (hrc : CastSuccSuccCondition_3 p (gam_2 c U)) :
    SubMembershipCondition_6 (evalEqZero_2 (m + 1) c) := by
  intro α γ hαγ k
  rw [subMembershipIdentity_12 hc, subMembershipIdentity_12 hc]
  obtain ⟨μ, hμ, hpos⟩ := gamPos hUI ok
  have h := leDefLeRflMem_2 hrc hαγ k μ hμ
  simp only [gam_2, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end ArtinLSeries.ProjectiveLineCones.DetUpdateRowAddSmulSelfTsubAddTsubTheory_2

namespace ArtinLSeries.ProjectiveLineCones.DetUpdateRowAddSmulSelfTsubAddTsubTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5 ArtinLSeries.ProjectiveLineCones.DetUpdateRowAddSmulSelfTsubAddTsubTheory_2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem matrixEqCone_10 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ) (hc : AntitoneCondition (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y)
    (hryImpl : CastSuccSuccCondition_3 p (gam_2 y U)) (hZImpl : IsUniformLocal fun ω α => Z α ω) {x : WittVectorSubfieldCarrier p} (hx : IsUnit x) (v : ℤ) :
    conePairing (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) =
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
  classical
  have hE : IsUniformLocal fun ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := aevalIdentityGt hZImpl _
  have hptImpl : ∀ α ω, aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]
    push_cast
    rfl
  have hL : (fun α ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact hptImpl α ω
  have hValueNonneg_33 : IsUniformLocal fun ω α => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (hptImpl α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) *
      (matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_53 r (v : WittVectorSubfieldCarrier p) := by
    rw [Matrix.one_mul]
    ext i l : 1
    simp only [Matrix.map_apply, matrixInProof_53]
    push_cast
    rfl
  have finiteIndexInProof_17 : coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v = ξ Z (matrixInProof_53 r (v : WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) y) :=
    calc coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v
        = S.gramEqDet (gam U) (m + 1) (fun α ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (evalEqZero_2 (m + 1) y) := coneEqGam S hy hU hUI hE
      _ = ξ (fun α ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (evalEqZero_2 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (evalEqZero_2 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (matrixInProof_53 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
            (evalEqZero_2 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ hZImpl hValueNonneg_33
            (ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (matrixInProof_53 r (v : WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) y) := by rw [hM]
  have hupImpl : ∀ s : WittVectorSubfieldCarrier p, ξ Z (matrixInProof_53 r s) (evalEqZero_2 (m + 1) y) = ξ Z 1 (evalEqZero_2 (m + 1) y) := by
    intro s
    have h := mulEqRed hξ.2 hZImpl (gamPosGam_2 hUI ok hy hryImpl) (T := matrixInProof_53 r s) (C := 1)
      (fun i j hij => (matrixEqOne_33 r s).1 hij) (fun i => by rw [(matrixEqOne_33 r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [finiteIndexInProof_17, hupImpl, ← hupImpl x]
  exact matrixEqCone_2 S hU hUI ok hξ hy hc hZImpl x

end ArtinLSeries.ProjectiveLineCones.DetUpdateRowAddSmulSelfTsubAddTsubTheory
