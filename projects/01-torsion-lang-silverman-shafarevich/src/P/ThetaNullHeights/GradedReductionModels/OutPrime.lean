module
public import P.ThetaNullHeights.GradedReductionModels.ConePrimeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem depthIdentity_5 {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : elimInr 𝒞.depth} (hvImpl : 𝒞.expBound v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = depthInProof_2 𝒞 (.inr y) := by
  rcases depthIdentity v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [depthInProof_2, Cone.expBound] at hvImpl
  · exact ⟨y, by simpa [depthInProof_2, Cone.expBound] using hvImpl, rfl⟩
  · simp [depthInProof_5, Cone.expBound, hp.ne'] at hvImpl

theorem outPrime_31 : ArithmeticAbelianHeightsCondition_302 := by
  classical
  intro naturalInProof_41 conjInProof_6 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let submoduleMatrixProjectiveVarieties : elimInr 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => depthInProof_2 𝒞 (.inr y)
  have hs : ∀ v : elimInr 𝒞.depth, 𝒞.expBound v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (submoduleMatrixProjectiveVarieties v).Monic ∧ v.1.2 = 0 := by
    intro v hvImpl
    obtain ⟨y, hy, rfl⟩ := depthIdentity_5 hp hvImpl
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom hdegImpl hlev hvalImpl using fun f =>
    naturalInProof_41 _ k _ (fun v => v.1.2) submoduleMatrixProjectiveVarieties s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (submoduleMatrixProjectiveVarieties v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (injectiveDepth 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have logHeightLeFinrank : ∀ (S : Type) [CommRing S] [Algebra k S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine hvalImpl f S _ fun v hvImpl => ?_
    obtain ⟨z, hz, rfl⟩ := depthIdentity_5 hp hvImpl
    exact conjInProof_6 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have hptImpl : ∀ (S : Type) [CommRing S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPointInProof y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => aevalEqZero_32 (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (hlev f).trans (hP.factorialBound_2 f), fun j => ?_, ?_, ?_⟩,
    fun f => (hdegImpl f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [logHeightLeFinrank k (x j) (hptImpl k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [logHeightLeFinrank S y (hptImpl S y hy), logHeightLeFinrank S y (hptImpl S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [logHeightLeFinrank S _ (by simpa only [coeffIdentity_37 ht] using hptImpl S y hy), logHeightLeFinrank S y (hptImpl S y hy)]
    exact hP.scale S y hy f t ht

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
