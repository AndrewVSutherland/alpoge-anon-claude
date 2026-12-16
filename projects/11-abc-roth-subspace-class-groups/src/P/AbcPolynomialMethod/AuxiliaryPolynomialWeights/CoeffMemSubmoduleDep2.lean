import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.Subfield3
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem wittVectorIdentity_25 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [DepWittVectorTheory.wittVectorIffCoeff] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem wittVectorIdentity_48 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : Pt p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : idealMvPowerSeries K (fun _ : ι => n) →+* S)
      (aevalIdentity p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((aevalIdentity p (fun _ : ι => n) K l).coeff j) = _
  rw [show (aevalIdentity p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : elimInr fun _ : ι => n) from
      dif_pos hj]
  exact depEqCoeff z _

theorem wittVectorIdentity_19 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : idealMvPowerSeries K dep →+* S) (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem mvPolynomialWittVector_9 {ι : Type} {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem wittVectorDep {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (idealMvPowerSeries
        K dep))
    (hw : ∀ b, WittVectorDegrees.AnalyticAtCondition Φ γ m (w b)) : WittVectorDegrees.AnalyticAtCondition Φ γ m (∑ b, WittVector.map (C : K →+* idealMvPowerSeries K dep) (c b)
        * w b) :=
  WittVectorDegrees.AnalyticAtCondition.mprInProof fun b _ => ((mvPolynomialWittVector_9 Φ hΦ m (c b)).mul (hw b)).of_eqImpl (zero_add γ)

theorem wittVectorGtAevalIdentity {ι ι' : Type} {naturalInProof_37 : ι' → ℕ} (Φ : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K naturalInProof_37)) {γ : ℤ} {m :
    ℕ}
    (z : Pt p ι (idealMvPowerSeries K naturalInProof_37)) (l : ι) (h : WittVectorDegrees.AnalyticAtCondition Φ γ m (z l)) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : idealMvPowerSeries K (fun _ : ι => m + 1) →+* idealMvPowerSeries K
        naturalInProof_37)
      (aevalIdentity p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [DepWittVectorTheory.wittVectorIffCoeff.1 (wittVectorIdentity_48 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem depSubfield (m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aevalIdentity p (fun _ : ι => m + 1)
        K l) :=
  (depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eqImpl (by simp)

omit [Fact p.Prime] in
theorem subfieldGtDep (m : ℕ) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ι => m + 1) => -(depInProof_3 p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (aevalIdentity p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (aevalIdentity p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : elimInr fun _ : ι => m + 1)
      from dif_pos hj']
  have h := WittVectorDegrees.mvPolynomialMembership_2 (R := K) (fun v : elimInr (fun _ : ι => m + 1) => -(depInProof_3 p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(depInProof_3 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [depInProof_3]
  rwa [hw] at h

theorem pMemSubmoduleDep_2 {m : ℕ} {P : idealMvPowerSeries K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ submoduleDep p (fun _ : ι => m + 1) K 1 γ := by
  have h := SigDepTheory.qMemSubmoduleDep_4 (p := p) (fun _ => le_rfl) hP
  simp only [SigDepTheory.univEqOne] at h
  exact depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hx

theorem coeffMemSubmoduleDep_5 {m : ℕ} {z : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ submoduleDep p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  pMemSubmoduleDep_2 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem coeffMemSubmoduleDep_4 {m : ℕ} {z : WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)}
    (hu : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ι => m + 1) => -(depInProof_3 p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (depInProof_3 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h1Impl a ha) (h2' a
      ha)
  have h3 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [SigDepTheory.univEqOne, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end General
end ExplicitBounds.SubspaceTheorem
