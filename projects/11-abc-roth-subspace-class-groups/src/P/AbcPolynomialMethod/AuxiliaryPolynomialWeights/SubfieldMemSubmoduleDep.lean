import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.Subfield
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem wittVectorIdentity_48 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : Pt p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : idealMvPowerSeries K (fun _ : ι => n) →+* S)
      (aevalIdentity p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((aevalIdentity p (fun _ : ι => n) K l).coeff j) = _
  rw [show (aevalIdentity p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : elimInr fun _ : ι => n) from dif_pos hj]
  exact depEqCoeff z _

private theorem wittVectorIdentity_19 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : idealMvPowerSeries K dep →+* S) (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem mvPolynomialWittVector_9 {ι : Type} {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem wittVectorDep {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (idealMvPowerSeries K dep))
    (hw : ∀ b, WittVectorDegrees.AnalyticAtCondition Φ γ m (w b)) : WittVectorDegrees.AnalyticAtCondition Φ γ m
        (∑ b, WittVector.map (C : K →+* idealMvPowerSeries K dep) (c b) * w b) :=
  WittVectorDegrees.AnalyticAtCondition.mprInProof fun b _ => ((mvPolynomialWittVector_9 Φ hΦ m (c b)).mul (hw b)).of_eqImpl (zero_add γ)

private theorem wittVectorGtAevalIdentity {ι ι' : Type} {naturalInProof_37 : ι' → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K naturalInProof_37))
    {γ : ℤ} {m : ℕ}
    (z : Pt p ι (idealMvPowerSeries K naturalInProof_37)) (l : ι) (h : WittVectorDegrees.AnalyticAtCondition Φ γ m (z l)) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        idealMvPowerSeries K (fun _ : ι => m + 1) →+* idealMvPowerSeries K naturalInProof_37)
      (aevalIdentity p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [DepWittVectorTheory.wittVectorIffCoeff.1 (wittVectorIdentity_48 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem depSubfield (m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (aevalIdentity p (fun _ : ι => m + 1) K l) :=
  (depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eqImpl (by simp)

private theorem subfieldGtDep (m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ι => m + 1) =>
        -(depInProof_3 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (aevalIdentity p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (aevalIdentity p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : elimInr fun _ : ι => m + 1) from dif_pos hj']
  have h := WittVectorDegrees.mvPolynomialMembership_2 (R := K) (fun v : elimInr (fun _ : ι => m + 1) =>
      -(depInProof_3 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(depInProof_3 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [depInProof_3]
  rwa [hw] at h

private theorem pMemSubmoduleDep_2 {m : ℕ} {P : idealMvPowerSeries K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ submoduleDep p (fun _ : ι => m + 1) K 1 γ := by
  have h := SigDepTheory.qMemSubmoduleDep_4 (p := p) (fun _ => le_rfl) hP
  simp only [SigDepTheory.univEqOne] at h
  exact depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hx

private theorem coeffMemSubmoduleDep_5 {m : ℕ} {z : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ submoduleDep p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  pMemSubmoduleDep_2 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeffMemSubmoduleDep_4 {m : ℕ} {z : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)}
    (hu : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ι => m + 1) =>
        -(depInProof_3 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ submoduleDep_2 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h1Impl := WittVectorDegrees.mvPolynomialIffPolynomialCondition.1 h1
  have h2' := WittVectorDegrees.mvPolynomialIff_3.1 h2
  refine depIffSupport_2.2 fun a ha => ?_
  have hw : Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (h1Impl a ha) (h2' a ha)
  have h3 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [SigDepTheory.univEqOne, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end General

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem isUnitDet_12 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hdetImpl : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hdetImpl i f)

theorem detNeZero_21 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hdetImpl : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (matrixWittVector_2 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (ResidueGeometry.PrimeFieldClosure p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnitDet_12 p N q d σ B hdetImpl i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold matrixWittVector_2 at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem depGtSubfield_3 (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (k : Fin N) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1)
      Finset.univ) 1 (explicitBounds_10 N q t) (subfieldInProof_67 p N q d t M i g a k) :=
  wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) _ _ fun b => depSubfield _ _

theorem subfieldMemSubmoduleDep_13 (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (k : Fin N) {l : ℕ} (hl : l < explicitBounds_10 N q t + 1) :
    (subfieldInProof_67 p N q d t M i g a k).coeff l ∈ submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
      (ResidueGeometry.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1)) := by
  have h := coeffMemSubmoduleDep_5 (c := 1) (depGtSubfield_3 p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeffMemSubmoduleDep_16 {K : Type} [Field K] {m : ℕ}
    (subringMvPolynomial_2 : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (wittVectorAevalIdentity p K m N subringMvPolynomial_2 k).coeff l ∈ submoduleDep p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := coeffMemSubmoduleDep_5 (c := 1)
    (wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) (subringMvPolynomial_2 k) _ fun b =>
        depSubfield (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem subfieldMemSubmoduleDep_12 (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (j : Fin N) {l : ℕ}
    (hl : l < explicitBounds_10 N q t + 1) :
    (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a j).coeff l ∈
      submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1)) := by
  have h := coeffMemSubmoduleDep_5 (c := 1)
    (wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) a _ fun b =>
        depSubfield (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d) _ (InrCarrier.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem subfieldMemSubmoduleDep_10 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < explicitBounds_10 N q t + 1) :
    (subfieldInProof_66 p N q d t σ B M i g a j).coeff l ∈
      submoduleDep_2 p (fun _ : InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1)) :=
  coeffMemSubmoduleDep_4
    (wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) _ _ fun k =>
      wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) a _ fun b =>
          depSubfield (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrierCarrier_3 N q d × Fin d) _ _)
    (wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) _ _ fun k =>
      wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) a _ fun b =>
          subfieldGtDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrierCarrier_3 N q d × Fin d) _ _) hl

private theorem wittVectorIdentity_56 {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (naturalInProof_37 : ι' → ℕ)
    (z : Pt p ι (idealMvPowerSeries K naturalInProof_37)) (c : κ → WittVector p K) (w : κ → WittVector p (idealMvPowerSeries K dep)) :
    WittVector.map (ev K dep z : idealMvPowerSeries K dep →+* idealMvPowerSeries K naturalInProof_37)
        (∑ b, WittVector.map (C : K →+* idealMvPowerSeries K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* idealMvPowerSeries K naturalInProof_37) (c b) * WittVector.map
          (ev K dep z : idealMvPowerSeries K dep →+* idealMvPowerSeries K naturalInProof_37) (w b) := by
  simp only [map_sum, map_mul, wittVectorIdentity_19, MvPolynomial.algebraMap_eq]

theorem subfieldMemSubmoduleDep_11 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (j : Fin N) {l : ℕ} (hl : l < explicitBounds_10 N q t + 1) :
    (subfieldInProof_77 p N q d t σ B M i g a j).coeff l ∈
      submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
        ((matrixZModEqProd N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1))) := by
  have hz : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (explicitBounds_10 N q t + 1) Finset.univ)
      ((matrixZModEqProd N q t + 1 : ℕ) : ℤ) (explicitBounds_10 N q t) (subfieldInProof_77 p N q d t σ B M i g a j) := by
    simp only [subfieldInProof_77, wittVectorAevalIdentity, Pt.map, AlgHom.toRingHom_eq_coe, wittVectorIdentity_56]
    exact wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) _ _ fun k => wittVectorGtAevalIdentity _ _ _
      ((((depSubfield _ _).pow _).mul (depGtSubfield_3 p N q d t M i g a k)).of_eqImpl
          (by push_cast; ring))
  have h := coeffMemSubmoduleDep_5 hz hl
  push_cast at h
  exact h

private theorem sumEqMatrixDim {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (iffIdealMemSpanSingleton matrixDim : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : iffIdealMemSpanSingleton * matrixDim = 1) (hSumIdentity_3 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, iffIdealMemSpanSingleton * a b * y' k b) +
      ∑ k, c k * iffIdealMemSpanSingleton * ∑ b, a b * (matrixDim * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, iffIdealMemSpanSingleton * a b * y' k b) +
      c k * iffIdealMemSpanSingleton * ∑ b, a b * (matrixDim * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (iffIdealMemSpanSingleton * a b * y' k b)) +
        c k * iffIdealMemSpanSingleton * (a b * (matrixDim * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, iffIdealMemSpanSingleton * a b * y' k b) = ∑ b, c k * (u k * (iffIdealMemSpanSingleton * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * iffIdealMemSpanSingleton * ∑ b, a b * (matrixDim * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * iffIdealMemSpanSingleton * (a b * (matrixDim * ∑ l, β k l * y b l - u k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hSumIdentity_3 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem subfieldEqWittVector_6 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1) (inrInl_36 N q d g k b, i) =
      (M : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) ^ matrixZModEqProd N q t *
          ∑ l, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
              fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (σ i (B g k l)) *
            aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b l, i) -
        aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (InrCarrier.u g k, i) ^ matrixZModEqProd N q t *
          aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i) := by
  simp only [subfieldInProof_17, mvPolynomialInProof_102, mvPolynomialInProof_155, inrInl_36, mvPolynomialInProof_107, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem wittVectorIdentity_166 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (explicitBounds_10 N q t + 1) (subfieldInProof_77 p N q d t σ B M i g a j) =
      WittVector.truncate (explicitBounds_10 N q t + 1) (∑ k,
          WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
              explicitBounds_10 N q t + 1) (matrixWittVector_2 p N q d σ B i g j k) *
        (aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (InrCarrier.u g k, i) ^ matrixZModEqProd N q t *
          ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
              InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M) * WittVector.map
                      (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
                          explicitBounds_10 N q t + 1) (a b) * aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                              (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i))) := by
  simp only [subfieldInProof_77, wittVectorAevalIdentity, Pt.map, AlgHom.toRingHom_eq_coe, wittVectorIdentity_56]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), wittVectorIdentity_48,
      subfieldInProof_67,
    map_mul (WittVector.map _)]

private theorem wittVectorIdentity_150 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (explicitBounds_10 N q t + 1) (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a j) =
      WittVector.truncate (explicitBounds_10 N q t + 1) (∑ k,
          WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
              explicitBounds_10 N q t + 1) (matrixWittVector_2 p N q d σ B i g j k) * WittVector.map
                  (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
                      explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M) *
        ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
            explicitBounds_10 N q t + 1) (a b) * ((M : WittVector p
                (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) ^ matrixZModEqProd N q t *
          ∑ l, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
              InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (σ i (B g k l)) * aevalIdentity p
                      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b l, i) -
            aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                    (InrCarrier.u g k, i) ^ matrixZModEqProd N q t * aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                        (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i))) := by
  have hWittVectorIdentity_2 : WittVector.truncate (explicitBounds_10 N q t + 1) (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a j) =
      WittVector.truncate (explicitBounds_10 N q t + 1)
        (∑ k, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
            explicitBounds_10 N q t + 1) (matrixWittVector_2 p N q d σ B i g j k * wittVectorSubfield_11 p N q t M) *
          ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
              InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (a b) * subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂
                      (explicitBounds_10 N q t + 1) (inrInl_36 N q d g k b, i)) := by
    simp only [subfieldInProof_76, subfieldInProof_66, Pt.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, wittVectorIdentity_19,
      MvPolynomial.algebraMap_eq, wittVectorIdentity_48]
  have e3Impl : (∑ k, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
      InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (matrixWittVector_2 p N q d σ B i g j k * wittVectorSubfield_11 p N q t M) *
      ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
          explicitBounds_10 N q t + 1) (a b) * subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)
              (inrInl_36 N q d g k b, i)) = ∑ k,
                  WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
                      InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                              (matrixWittVector_2 p N q d σ B i g j k) * WittVector.map
                              (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
                                  explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M) *
        ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
            explicitBounds_10 N q t + 1) (a b) * ((M : WittVector p
                (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) ^ matrixZModEqProd N q t *
          ∑ l, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
              InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (σ i (B g k l)) * aevalIdentity p
                      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b l, i) -
            aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                    (InrCarrier.u g k, i) ^ matrixZModEqProd N q t * aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                        (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i)) := by
    simp only [map_mul, subfieldEqWittVector_6]
  rw [hWittVectorIdentity_2, e3Impl]

theorem wittVectorIdentity_128 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (hdetImpl : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a j) =
      WittVector.truncate (explicitBounds_10 N q t + 1)
        ((subfieldInProof_77 p N q d t σ B M i g a + subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a) j) := by
  have hM0Impl : (M : WittVector p (ResidueGeometry.PrimeFieldClosure p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (ResidueGeometry.PrimeFieldClosure p)).coeff 0 = (M : ResidueGeometry.PrimeFieldClosure p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p M).1 h0)
  have hm : WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
      explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M) * (M : WittVector p
          (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) ^ matrixZModEqProd N q t = 1 := by
    have h1 : wittVectorSubfield_11 p N q t M * (M : WittVector p (ResidueGeometry.PrimeFieldClosure p)) ^ matrixZModEqProd N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hM0Impl).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hSumIdentity_3 : ∀ l, ∑ k, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
      InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (matrixWittVector_2 p N q d σ B i g j k) * WittVector.map
              (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                  (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : matrixWittVector_2 p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnitDet_12 p N q d σ B hdetImpl i g)
    have h := congrArg (fun A => WittVector.map
        (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a j =
      (∑ k, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
          explicitBounds_10 N q t + 1) (matrixWittVector_2 p N q d σ B i g j k) *
        (aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (InrCarrier.u g k, i) ^ matrixZModEqProd N q t *
          ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
              InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M) * WittVector.map
                      (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
                          explicitBounds_10 N q t + 1) (a b) * aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                              (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i))) +
                                  (∑ k, WittVector.map
                                      (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
                                          InrCarrier N q d × Fin d =>
                                                  explicitBounds_10 N q t + 1)
                                                      (matrixWittVector_2 p N q d σ B i g j k) * WittVector.map
                                                      (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
                                                          InrCarrier N q d × Fin d =>
                                                                  explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M) *
        ∑ b, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
            explicitBounds_10 N q t + 1) (a b) * ((M : WittVector p
                (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) ^ matrixZModEqProd N q t *
          ∑ l, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
              InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (σ i (B g k l)) * aevalIdentity p
                      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y b l, i) -
            aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                    (InrCarrier.u g k, i) ^ matrixZModEqProd N q t * aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                        (ResidueGeometry.PrimeFieldClosure p) (InrCarrier.y' g k b, i))) := by
    simp only [subfieldInProof_37]
    exact sumEqMatrixDim (fun k => WittVector.map
        (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
            (matrixWittVector_2 p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
                    InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d =>
          explicitBounds_10 N q t + 1) (wittVectorSubfield_11 p N q t M)) ((M :
              WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) ^ matrixZModEqProd N q
                  t) (fun k => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                      (InrCarrier.u g k, i) ^ matrixZModEqProd N q t)
      (fun b => WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ :
          InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (a b))
                  (fun b l => aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                      (InrCarrier.y b l, i)) (fun k b =>
                          aevalIdentity p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                                  (InrCarrier.y' g k b, i)) j hm hSumIdentity_3
  rw [key, Pi.add_apply, map_add, map_add, wittVectorIdentity_166, wittVectorIdentity_150]

private theorem depGtSubfield_4 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1)
      Finset.univ) ((matrixZModEqProd N q t + 1 : ℕ) : ℤ) (explicitBounds_10 N q t)
      (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1) (inrInl_36 N q d g k b, i)) := by
  rw [subfieldEqWittVector_6, sub_eq_add_neg]
  have hM' : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (explicitBounds_10 N q t + 1) Finset.univ) 0 (explicitBounds_10 N q t)
      (M : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
      fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)) M]
    exact mvPolynomialWittVector_9 _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) _ _
  have h1 := (hM'.pow (matrixZModEqProd N q t)).mul (wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c)
    (fun l => σ i (B g k l)) _ fun l => depSubfield (p := p) (K := ResidueGeometry.PrimeFieldClosure p)
        (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t) (InrCarrier.y b l, i))
  have h2 := ((depSubfield (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t)
      (InrCarrier.u g k, i)).pow (matrixZModEqProd N q t)).mul
    (depSubfield (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ι := InrCarrier N q d × Fin d) (explicitBounds_10 N q t)
        (InrCarrier.y' g k b, i))
  refine (h1.mono SigDepTheory.monotoneDep ?_).add (h2.mono SigDepTheory.monotoneDep ?_).existsCharZeroIsAlgClosed
  · push_cast
    omega
  · push_cast
    omega

theorem subfieldMemSubmoduleDep_15 (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < explicitBounds_10 N q t + 1) :
    (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a j).coeff l ∈
      submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
        ((matrixZModEqProd N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (explicitBounds_10 N q t + 1))) := by
  have hz : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (explicitBounds_10 N q t + 1) Finset.univ) ((matrixZModEqProd N q t + 1 : ℕ) : ℤ) (explicitBounds_10 N q t)
      (subfieldInProof_76 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g a j) := by
    simp only [subfieldInProof_76, subfieldInProof_66, Pt.map, AlgHom.toRingHom_eq_coe, wittVectorIdentity_56]
    exact wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) _ _ fun k =>
      wittVectorDep _ (fun c => WittVectorDegrees.mvPolynomialMembership _ c) a _ fun b =>
        wittVectorGtAevalIdentity _ _ _ (depGtSubfield_4 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i g k b)
  have h := coeffMemSubmoduleDep_5 hz hl
  push_cast at h
  exact h
end Points

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
