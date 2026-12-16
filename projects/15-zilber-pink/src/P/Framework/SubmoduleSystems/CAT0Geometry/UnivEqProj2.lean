module

public import P.Framework.SubmoduleSystems.CAT0Geometry.SumEquivBIdentityGt
import P.Framework.SubmoduleSystems.CAT0Geometry.IccDistCondition

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceConvexTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

private theorem bddAboveGtDist_2 {S : Set X} {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) (y : X) :
    BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := by
  refine ⟨(r + dist x y) ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact pow_le_pow_left₀ dist_nonneg (by linarith [dist_triangle (s : X) x y, h s s.2]) 2

theorem cMemK {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧
      ∀ K, IsClosedConvexNonempty K → S ⊆ K → c ∈ K := by
  obtain ⟨x0, hx0⟩ := ne
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  set f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have digitInProof : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y s hs => le_ciSup (bddAboveGtDist_2 h y) ⟨s, hs⟩
  have valuationLeOne_2 : ∀ y a, (∀ s ∈ S, dist s y ^ 2 ≤ a) → f y ≤ a := fun y a ha =>
    ciSup_le fun s => ha s s.2
  have sc : IccDistCondition f := fun y z t ht => valuationLeOne_2 _ _ fun s hs => by
    nlinarith [dist_sq_geodesicPoint_le y z s ht, digitInProof y s hs, digitInProof z s hs, ht.1, ht.2]
  have cl : ∀ a, IsClosed {y | f y ≤ a} := fun a => by
    simp only [f, fun y => ciSup_le_iff (a := a) (bddAboveGtDist_2 h y), Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
  have pairIdentity : ∀ y, 0 ≤ f y := fun y => Real.iSup_nonneg fun s => sq_nonneg _
  obtain ⟨c, -, hc⟩ := IccDistCondition.existsMatrixIsUnit IsClosedConvexNonempty.aevalIdentity_23 sc cl pairIdentity
  have hCIdentity_6 : ∀ y, f y ≤ f c → c = y := fun y hy =>
    xEqY_18 (by linarith [hc y trivial])
  refine ⟨c, fun s hs => ?_, fun e he => (hCIdentity_6 _ (valuationLeOne_2 _ _ fun s hs => ?_)).symm,
    fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := valuationLeOne_2 x _ fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    nlinarith [digitInProof c s hs, hc x trivial, sq_nonneg (dist c x), dist_nonneg (x := s) (y := c),
      dist_nonneg.trans (h x0 hx0)]
  · obtain ⟨s', hs', rfl⟩ : s ∈ e '' S := by rwa [he]
    simpa [e.dist_eq] using digitInProof c s' hs'
  · obtain ⟨hp, mulRingNorm⟩ := projLeDist hK c
    refine hCIdentity_6 _ (valuationLeOne_2 _ _ fun s hs => ?_) ▸ hp
    have := digitInProof c s hs
    rw [dist_comm] at this ⊢
    linarith [mulRingNorm s (hSK hs), sq_nonneg (dist c (proj K c))]

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem distLeR_2 {K : Set X} (hK : IsClosedConvexNonempty K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hd, hfix, hc⟩ := cMemK (S := Set.range fun g : G => g • x)
    ⟨x, 1, one_smul G x⟩ (x := x) (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hc K hK (by rintro _ ⟨g, rfl⟩; exact hx g),
    fun g => hfix (IsometryEquiv.constSMul g) ?_, ?_⟩
  · exact MulAction.smul_orbit g x
  · simpa [dist_comm] using hd x ⟨1, one_smul G x⟩

theorem distLeR (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp, hd⟩ := distLeR_2 (G := G) IsClosedConvexNonempty.aevalIdentity_23 x r (fun _ => trivial) h
  exact ⟨p, hp, hd⟩

theorem mulActionFixedPoints (h : (MulAction.fixedPoints G X).Nonempty) :
    IsClosedConvexNonempty (MulAction.fixedPoints G X) where
  closed := by
    simp only [MulAction.fixedPoints, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  convex x hx y hy t ht := MulAction.mem_fixedPoints.mpr fun g => by
    rw [isometrySmulClosureEq g x y ht, MulAction.mem_fixedPoints.mp hx g, MulAction.mem_fixedPoints.mp hy g]
  ne := h

theorem univEqProj [Nonempty X] [Fintype G] (y : X) :
    distBoundInter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ (1 / Fintype.card G : ℝ) :=
    fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by simp [hn]
  have hm := distBound_107 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) h0 h1
    (proj (MulAction.fixedPoints G X) y)
  set b := distBoundInter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
  have hfix : b ∈ MulAction.fixedPoints G X := MulAction.mem_fixedPoints.mpr fun g => by
    have he := sumEquivBIdentityGt Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
      h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact (kMembershipRangeGt Finset.univ _ (fun g => g • y) h0 h1 (isometry_smul X g)).trans he
  have hF := mulActionFixedPoints ⟨b, hfix⟩
  have avg : ∀ p ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist p (g • y) ^ 2 = dist p y ^ 2 := fun p hp => by
    have hg : ∀ g : G, dist p (g • y) = dist p y := fun g => by
      rw [← dist_smul g p y, MulAction.mem_fixedPoints.mp hp g]
    simp [hg, hn]
  rw [avg b hfix, avg _ (projMembership hF y)] at hm
  refine pEqProj hF hfix ?_
  rw [dist_comm y b, dist_comm y]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hm

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceConvexTheory
