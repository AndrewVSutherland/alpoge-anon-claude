module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RenameEqTotalDegree

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def polynomialMvPolynomial_3 (v : elimInr fun _ : Fin d => n) : WittVectorDegrees.V d := v.1

theorem injectiveElimInr_3 : Function.Injective (polynomialMvPolynomial_3 : elimInr (fun _ : Fin d => n) → WittVectorDegrees.V d) :=
  fun _ _ h => Subtype.ext h

theorem univEqOne {ι : Type} [Fintype ι] [DecidableEq ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 :=
  funext fun l => if_pos (Finset.mem_univ l)

theorem finsuppIdentity_6 (a : ProjectiveVarietiesCondition fun _ : Fin d => n) :
    (Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain polynomialMvPolynomial_3) : ℝ) = asIdealEqP p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain polynomialMvPolynomial_3) =
      Finsupp.weight (depInProof_3 p n Finset.univ) a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
    | single v k =>
      rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
      simp only [depInProof_3, Finset.mem_univ, if_true, Nat.sub_self, add_zero, WittVectorDegrees.depInProof_15, polynomialMvPolynomial_3]
  have h := finsuppEqPow (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  rw [univEqOne] at h
  rw [e, mul_div_assoc', eq_div_iff hp, h]

variable {K : Type} [Field K]

theorem bEqMapDomain {Q : idealMvPowerSeries K fun _ : Fin d => n} {b : WittVectorDegrees.V d →₀ ℕ}
    (hb : b ∈ (rename polynomialMvPolynomial_3 Q).support) : ∃ a ∈ Q.support, b = a.mapDomain polynomialMvPolynomial_3 := by
  classical
  rw [support_rename_of_injective injectiveElimInr_3] at hb
  exact (Finset.mem_image.1 hb).imp fun a ⟨ha, e⟩ => ⟨ha, e.symm⟩

theorem renameInProof {N : ℝ} {Q : idealMvPowerSeries K fun _ : Fin d => n} (hQ : Q ∈ submoduleDep p _ K 1 N) :
    WittVectorDegrees.PolynomialCondition (WittVectorDegrees.depInProof_15 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename polynomialMvPolynomial_3 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := bEqMapDomain hb
  apply Nat.le_floor
  rw [finsuppIdentity_6]
  gcongr
  exact depIffSupport.1 hQ a ha

theorem renameInProof_2 {θ : ℝ} (hθ : 0 < θ) {Q : idealMvPowerSeries K fun _ : Fin d => n} (hQ : Q ∈ submoduleDep_7 p _ K 1 θ) :
    WittVectorDegrees.SupportFinsuppCondition (WittVectorDegrees.depInProof_15 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename polynomialMvPolynomial_3 Q) := by
  have hc : (0 : ℝ) < (p : ℝ) ^ n / p := by have := (Fact.out : p.Prime).pos; positivity
  intro b hb
  obtain ⟨a, ha, rfl⟩ := bEqMapDomain hb
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), finsuppIdentity_6]
  gcongr
  exact depIffSupport_5.1 hQ a ha

theorem renameMemSupported (Q : idealMvPowerSeries K fun _ : Fin d => n) :
    rename polynomialMvPolynomial_3 Q ∈ supported K {v : WittVectorDegrees.V d | WittVectorDegrees.wittVector_52 v < n * d} := by
  classical
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename polynomialMvPolynomial_3 Q)).trans ?_
  intro v hvImpl
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hvImpl)
  show u.1.2 * d + (u.1.1 : ℕ) < n * d
  have h := Nat.mul_le_mul_right d (show u.1.2 + 1 ≤ n from u.2)
  rw [add_mul] at h
  have := u.1.1.2
  omega

theorem renameIdentity_4 (z : Pt p (Fin d) K) (Q : idealMvPowerSeries K fun _ : Fin d => n) :
    WittVectorDegrees.trans z (rename polynomialMvPolynomial_3 Q) = rename polynomialMvPolynomial_3 (algebraicIndependentEqZero _ K z Q) := by
  rw [algebraicIndependentEqZero, subfieldIdentity, WittVectorDegrees.trans, WittVectorDegrees.ev, aeval_rename]
  change ev K (fun _ : Fin d => n) (fun i => WittVectorDegrees.coeffEqSupport p K _ (z i) + WittVectorDegrees.aevalIdentity p K i) Q = _
  refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) Q
  rw [Pt.addIdentity_41, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [Pt.map, WittVectorDegrees.coeffEqSupport]
  · refine TruncatedWittVector.ext fun j => ?_
    simp [WittVector.coeff_truncate, Pt.map, aevalIdentity, WittVectorDegrees.aevalIdentity, j.2, polynomialMvPolynomial_3]
    exact (rename_X (R := K) polynomialMvPolynomial_3 (⟨(i, j), j.2⟩ : elimInr fun _ : Fin d => n)).symm

omit [Fact p.Prime] in
theorem gEqZero_3 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K}
    (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  classical
  let S : Finset K := (Finset.range (D + 1)).image Nat.cast
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb => CharP.natCast_injOn_Iio K p
      (show a < p by simp at ha; omega) (show b < p by simp at hb; omega), Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S) (fun i => ?_) fun x hx => ?_
  · rw [hS]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    convert h (fun i => (k i : ℤ)) (fun i => by have := Finset.mem_range.1 (hk i); omega) using 3
    exact funext fun i => by simp [hkx]

theorem normLePow (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : idealMvPowerSeries K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨B, hB⟩ := WittVectorDegrees.constantCoeffEqZero_3 (n * d) M
  refine ⟨B, fun p _ hBLtP K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hAevalGtElim
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    apply Nat.floor_le_of_le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := by gcongr
      _ = M * (θ * ((p : ℝ) ^ n / p)) := by ring
      _ ≤ M * ((⌊θ * ((p : ℝ) ^ n / p)⌋₊ : ℝ) + 1) := by gcongr; exact (Nat.lt_floor_add_one _).le
      _ = ((M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; ring
  have negYInProof : rename polynomialMvPolynomial_3 Q ≠ 0 := fun h =>
    hAevalGtElim (rename_injective polynomialMvPolynomial_3 injectiveElimInr_3 (h.trans (map_zero _).symm))
  obtain ⟨H, hH0, hAevalEqAlgebraMap_4, hPeriodicIdentity_2⟩ := hB (WittVectorDegrees.depInProof_37 (p := p) (n := d) (k := K)) (rename polynomialMvPolynomial_3 Q) _ _
    negYInProof (renameMemSupported Q) (renameInProof hQ) (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegImpl⟩ := WittVectorDegrees.LeWeightOfNeZeroExistsRenameEqOfTheory.renameEqTotalDegree hBLtP hAevalEqAlgebraMap_4
  apply hH0
  suffices hz : H₀ = 0 by rw [hz, map_zero]
  refine gEqZero_3 hBLtP hdegImpl fun ω mapDomainInProof_5 => ?_
  have key := hPeriodicIdentity_2 (WittVectorDegrees.trans (wittVector_2 p K ω)) (WittVectorDegrees.supportedToSubring _) (WittVectorDegrees.shiftGt_4 _) (by
    rw [renameIdentity_4]
    exact renameInProof_2 hθ (hω ω mapDomainInProof_5))
  rw [WittVectorDegrees.constantCoeffIdentity_3, WittVectorDegrees.ev, aeval_rename] at key
  simpa [Function.comp_def, wittVectorIdentity_8, aeval_eq_eval] using key

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition
