import P.PureShimuraVarieties.DerivativeEstimates.ZAnalyticAt
import P.PureShimuraVarieties.DerivativeEstimates.ValuationEqPow

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.InvariantKernel.onePoint_31
open Matrix Complex Filter Topology Metric PureShimura.L PureShimura.AutomorphicForms.Y PureShimura.Z.submonoidCondition
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 mulAssocMulNonsingInvCancelLeft mulEqLie subalgebraIffAnalyticAt)
open PureShimura.AutomorphicForms (adjoinEqA BasisAevalIdentityCondition idealInProof cardEqT)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulEqArithmeticAction)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} {ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k : ℕ} {x : MatrixMvPolynomialCondition D.n ℝ} {Z Z' n : MatrixMvPolynomialCondition D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} {W : AddSubmonoid (MatrixMvPolynomialCondition D.n ℂ)}
  {ι : Type} {v : ι → MatrixMvPolynomialCondition D.n ℂ}

variable (ψ k x Z S W) in
def PolynomialIdentityExpCondition : Prop := ∀ s ∈ W, SubringLamCondition x (s + Z) ∧ ‖val ψ k x (s + Z)‖ ≤ S
variable (cn : BasisAevalIdentityCondition) (h : Ab 𝒲) (w : ∀ s ∈ W, s ∈ 𝒲)
include cn h w
theorem PolynomialIdentityExpCondition.polynomialIdentity_2 (b : PolynomialIdentityExpCondition ψ k x Z S W) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (d : OnePointSignIdentityDistAbsData ψ k n P c) (hn : ∀ r : ℝ, (r : ℂ) • n ∈ W) {t : ℝ}
    (t0 : 0 ≤ t) : PolynomialIdentityExpCondition ψ k x ((I * t) • n + Z) (Real.exp (c * t) * S) W := fun s hs => by
  have o := (b s hs).1
  have m1 := add_mem (w s hs) m
  have prodEqMul : n ∈ 𝒲 := by simpa using w _ (hn 1)
  have co := fun (ζ : ℂ) z => castGtDistinct (ψ := ψ) (k := k) cn h hx m1 (𝒲.smul_mem ζ prodEqMul) o (d.ok _ (epsilonSpecOfReal o).1 ζ z)
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (h.subgroupEquiv_2 m1) x hx _ (epsilonSpecOfReal o)).1)
  have i := t0.trans_eq (valuationBound_10 t).symm
  rw [add_left_comm, (co _ i).2, norm_div, div_le_iff₀ j, mul_assoc]
  refine ⟨(co _ i).1, d.valuationBound _ (epsilonSpecOfReal o).1 _ (fun r => ?_) t t0⟩
  have := (b _ (add_mem (hn r) hs)).2
  rwa [add_assoc, (co _ (ofReal_im r).ge).2, norm_div, div_le_iff₀ j] at this
variable (d : ∀ i, OnePointSignIdentityDistAbsData ψ k (v i) P c ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ W)
include d
theorem PolynomialIdentityExpCondition.mprInProof (b : PolynomialIdentityExpCondition ψ k x 0 S W) (hx : x ∈ D.X) {t : ι → ℝ} (t0 : ∀ i, 0 ≤ t i) (s : Finset ι) :
    PolynomialIdentityExpCondition ψ k x (∑ i ∈ s, (I * t i) • v i) (Real.exp (c * ∑ i ∈ s, t i) * S) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using b
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, mul_add, Real.exp_add, mul_assoc]
    exact ih.polynomialIdentity_2 cn h w hx (sum_mem fun i _ => by rw [mul_smul]; exact 𝒲.smul_mem _ (w _ ((d i).2 _))) (d i).1 (d i).2 (t0 i)
theorem shift (hx : x ∈ D.X) (m : Z ∈ 𝒲) (o : SubringLamCondition x Z) (r : ι → ℝ) (s : Finset ι) : SubringLamCondition x (∑ i ∈ s, (r i : ℂ) • v i + Z) ∧
    ((∀ i, ∃ m : ℤ, r i = P * m) → val ψ k x (∑ i ∈ s, (r i : ℂ) • v i + Z) = val ψ k x Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, zero_add]; exact ⟨o, fun _ => rfl⟩
  | insert i s n ih =>
    have co := castGtDistinct (ψ := ψ) (k := k) cn h hx (add_mem (sum_mem fun i _ => w _ ((d i).2 (r i))) m) (w _ ((d i).2 (r i))) ih.1
      ((d i).1.ok _ (epsilonSpecOfReal ih.1).1 _ (ofReal_im _).ge)
    rw [Finset.sum_insert n, add_assoc]
    refine ⟨co.1, fun e => co.2.trans ?_⟩
    obtain ⟨m, e'⟩ := e i
    rw [e', (d i).1.mapsToIdentity _ (epsilonSpecOfReal ih.1).1]
    exact ih.2 e
theorem algebraMapIdentity [Fintype ι] (hψ : D.OpensDifferentiableAtToMulData ψ) (ch : MatrixIsOpenConvexIsConnectedData D) (P0 : 0 < P) (sp : ∀ s ∈ W, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i)
    {K : Set (MatrixMvPolynomialCondition D.n ℝ)} (hK : IsCompact K ∧ K ⊆ D.X) : ∃ S, ∀ x ∈ K, PolynomialIdentityExpCondition ψ k x 0 S W := by
  have ok : ∀ x ∈ D.X, ∀ r : ι → ℝ, SubringLamCondition x (∑ i, (r i : ℂ) • v i) := fun x hx r => by
    simpa only [add_zero] using (shift cn h w d hx (zero_mem _) (valuationBound_17 hx) r Finset.univ).1
  have m : ∀ z : ι → ℂ, ∑ i, z i • v i ∈ 𝒲 := fun z => sum_mem fun i _ => 𝒲.smul_mem _ (by simpa using w _ ((d i).2 1))
  obtain ⟨S, hS⟩ := (((isCompact_closedBall (0 : ι → ℝ) P).image (f := fun r i => (r i : ℂ)) (by fun_prop)).prod
    (hK.1.image_of_continuousOn (ch.analyticAtGtPolynomial.2.mono hK.2))).exists_bound_of_continuousOn
      (f := fun q : (ι → ℂ) × (Fin ch.N → ℂ) => val ψ k (ch.pt q.2) (∑ i, q.1 i • v i)) (by
        rintro ⟨_, _⟩ ⟨⟨r, -, rfl⟩, x, hx, rfl⟩
        have u := (ch.bij.2 x (hK.2 hx)).1
        exact (analyticAtInProof_22 cn hψ ch (F := fun z : ι → ℂ => ∑ i, z i • v i) (Finset.analyticAt_fun_sum _ fun i _ =>
          AnalyticAt.smul (f := fun z : ι → ℂ => z i) (g := fun _ => v i) (analyticAt_pi_iff.1 analyticAt_id i) analyticAt_const) (fun z => h.subgroupEquiv_2 (m z)) u
            (ok _ (ch.bij.1 _ u).1 r)).continuousAt.continuousWithinAt)
  refine ⟨S, fun x hx s hs => ?_⟩
  obtain ⟨r, rfl⟩ := sp s hs
  rw [add_zero]
  refine ⟨ok x (hK.2 hx) r, ?_⟩
  choose n r' tendstoGtAtTop r1 e using fun i => polynomialIdentity P0 (r i)
  have b := hS (_, _) ⟨⟨r', mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg P0.le).2 fun i => (Real.norm_of_nonneg (tendstoGtAtTop i)).trans_le (r1 i)),
    rfl⟩, x, hx, rfl⟩
  have e' : ∑ i, (r i : ℂ) • v i = ∑ i, ((P * n i : ℝ) : ℂ) • v i + ∑ i, (r' i : ℂ) • v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, ← ofReal_add, ← e]
  rw [e', (shift cn h w d (hK.2 hx) (m _) (ok x (hK.2 hx) r') (fun i => P * n i) Finset.univ).2 fun i => ⟨_, rfl⟩,
    ← (ch.bij.2 x (hK.2 hx)).2.1]
  exact b

end PureShimura.InvariantKernel.onePoint_31
