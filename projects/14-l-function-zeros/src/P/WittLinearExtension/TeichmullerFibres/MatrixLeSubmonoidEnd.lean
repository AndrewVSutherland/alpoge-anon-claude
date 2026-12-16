module
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.WittLinearExtension.TeichmullerFibres.MatrixNonneg
public import P.WittLinearExtension.TeichmullerFibres.MatrixLeSubmonoidEnd2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem matrixLeSubmonoidEnd_5 (hW : ZeroFreeHalfPlane.IooCondition) (hZImpl : IsUniformLocal Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p)
    (hUdImpl : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, AntitoneCondition n (d k))
    (hgd : ∀ k ∈ l, CastSuccSuccCondition_2 p (gam (U k)) (gam_2 (d k) (U k))) {v : ℤ} {τ : ι → MonotoneCharZeroCondition p W.M}
    (hτ : ∀ k ∈ l, SubmoduleZModFixOnePointData S n (U k) Z v (d k) (τ k)) {w : MonotoneCharZeroCondition p W.M} (hw : w.MatrixSubmonoidEndCondition) :
    (l.map fun k => conePairing (τ k) w).sum ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (coneRev S n (gamSum_2 l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : MeasurableConditionCondition n (gamSum_2 ([] : List ι) d U) := gamSum (p := p) [] (by simp) (by simp) (by simp)
    have hz : coneRev S n (gamSum_2 ([] : List ι) d U) Z (some v) = 0 := by
      have h := coneRevEq S h0 0 hZImpl (some v)
      have e : (0 : ℝ≥0) • gamSum_2 ([] : List ι) d U = gamSum_2 ([] : List ι) d U := by simp [gamSum_2]
      rw [e] at h
      simpa using h
    rw [hz, submonoidEnd.valueEqZero_29]
    simp
  | cons a l ih =>
    have halImpl : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have charZeroSubEqZero : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hEqInProof_37 : MeasurableConditionCondition n (gam_2 (d a) (U a)) := gam_7 (hd a charZeroSubEqZero) (hU a charZeroSubEqZero).measurableSet (hUI a charZeroSubEqZero)
    have hSubmoduleLeH : MeasurableConditionCondition n (gamSum_2 l d U) := gamSum l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : gamSum_2 (a :: l) d U = gam_2 (d a) (U a) + gamSum_2 l d U := by simp [gamSum_2]
    have prodMulDistribHprod : coneRev S n (gamSum_2 (a :: l) d U) Z (some v) =
        coneRev S n (gamSum_2 l d U) Z (some v) ⊞₂ coneAevalIdentity S n (gam_2 (d a) (U a)) Z v := by
      rw [hsum, addIdentity_40 S hEqInProof_37 hSubmoduleLeH hZImpl, boxMidIdentityEq]
      rfl
    have transvectionInProof_6 : conePairing (coneRev S n (gamSum_2 l d U) Z (some v)) (coneAevalIdentity S n (gam_2 (d a) (U a)) Z v) = 0 := by
      have h1 := matrixIdentity_32 S hSubmoduleLeH hEqInProof_37 hZImpl (some v)
      rw [show coneAevalIdentity S n (gam_2 (d a) (U a)) Z v = coneRev S n (gam_2 (d a) (U a)) Z (some v) from rfl, h1,
        coneIdentity_32 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) hEqInProof_37]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact coneEqZero_3 (hUdImpl k (hsub k hk) a charZeroSubEqZero fun h => halImpl (h ▸ hk)) _ _
    have hpos : 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (gamSum_2 l d U) Z (some v))) (τ a) :=
      (hτ a charZeroSubEqZero).pos _ ((submoduleMatrix_22 S hSubmoduleLeH hZImpl (some v)).impMono hZImpl.1)
    have logInProof_154 := matrixLeGam S hW (hU a charZeroSubEqZero) (hUI a charZeroSubEqZero) hZImpl (hd a charZeroSubEqZero) (hgd a charZeroSubEqZero) (hτ a charZeroSubEqZero) hw
      (z₀ := coneRev S n (gamSum_2 l d U) Z (some v)) (by rw [transvectionInProof_6]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => hUdImpl k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, prodMulDistribHprod]
    linarith

theorem matrixLeSubmonoidEnd_6 (hW : ZeroFreeHalfPlane.IooCondition) (hZImpl : IsUniformLocal Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p)
    (hUdImpl : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, AntitoneCondition n (d k)) (hfd : ∀ k ∈ l, UnivFilterCondition_2 p (gam_2 (d k) (U k)))
    (hgd : ∀ k ∈ l, CastSuccSuccCondition_2 p (gam (U k)) (gam_2 (d k) (U k))) {v : ℤ} {τ : ι → MonotoneCharZeroCondition p W.M}
    (hτ : ∀ k ∈ l, SubmoduleZModFixOnePointData S n (U k) Z v (d k) (τ k)) {w : MonotoneCharZeroCondition p W.M} (hw : w.MatrixSubmonoidEndCondition) :
    (l.map fun k => conePairing (τ k) w).sum ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p none) (coneRev S n (gamSum_2 l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : MeasurableConditionCondition n (gamSum_2 ([] : List ι) d U) := gamSum (p := p) [] (by simp) (by simp) (by simp)
    have hz : coneRev S n (gamSum_2 ([] : List ι) d U) Z none = 0 := by
      have h := coneRevEq S h0 0 hZImpl none
      have e : (0 : ℝ≥0) • gamSum_2 ([] : List ι) d U = gamSum_2 ([] : List ι) d U := by simp [gamSum_2]
      rw [e] at h
      simpa using h
    rw [hz, submonoidEnd.valueEqZero_29]
    simp
  | cons a l ih =>
    have halImpl : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have charZeroSubEqZero : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hEqInProof_37 : MeasurableConditionCondition n (gam_2 (d a) (U a)) := gam_7 (hd a charZeroSubEqZero) (hU a charZeroSubEqZero).measurableSet (hUI a charZeroSubEqZero)
    have hSubmoduleLeH : MeasurableConditionCondition n (gamSum_2 l d U) := gamSum l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : gamSum_2 (a :: l) d U = gam_2 (d a) (U a) + gamSum_2 l d U := by simp [gamSum_2]
    have prodMulDistribHprod : coneRev S n (gamSum_2 (a :: l) d U) Z none =
        coneRev S n (gamSum_2 l d U) Z none ⊞₂ coneRev_2 S n (gam_2 (d a) (U a)) Z := by
      rw [hsum, addIdentity_40 S hEqInProof_37 hSubmoduleLeH hZImpl, boxMidIdentityEq]
      rfl
    have transvectionInProof_6 : conePairing (coneRev S n (gamSum_2 l d U) Z none) (coneRev_2 S n (gam_2 (d a) (U a)) Z) = 0 := by
      have h1 := matrixIdentity_32 S hSubmoduleLeH hEqInProof_37 hZImpl none
      rw [show coneRev_2 S n (gam_2 (d a) (U a)) Z = coneRev S n (gam_2 (d a) (U a)) Z none from rfl, h1,
        coneIdentity_32 l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) hEqInProof_37]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact coneEqZero_3 (hUdImpl k (hsub k hk) a charZeroSubEqZero fun h => halImpl (h ▸ hk)) _ _
    have hpos : 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (gamSum_2 l d U) Z none)) (τ a) :=
      (hτ a charZeroSubEqZero).pos _ ((submoduleMatrix_22 S hSubmoduleLeH hZImpl none).impMono hZImpl.1)
    have logInProof_154 := matrixLeSubmonoidEnd_4 S hW (hU a charZeroSubEqZero) (hUI a charZeroSubEqZero) hZImpl (hd a charZeroSubEqZero) (hfd a charZeroSubEqZero) (hgd a charZeroSubEqZero) (hτ a charZeroSubEqZero) hw
      (z₀ := coneRev S n (gamSum_2 l d U) Z none) (by rw [transvectionInProof_6]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => hUdImpl k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, prodMulDistribHprod]
    have hptImpl : SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p none = OnePoint.infty := rfl
    rw [hptImpl] at ih'
    rw [hptImpl]
    linarith

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
