import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



section opensInProof_12
open AlgebraicGeometry CategoryTheory Topology

lemma mulNeZeroSubring {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : IsUnitAt z f) (hg : IsUnitAt z g) : IsUnitAt z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma powNeZeroSubring {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : IsUnitAt z f) (n : ℕ) : IsUnitAt z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma powIdentity_526 {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma powIdentity_1096 {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have hcyImpl : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ hcyImpl)]

theorem hunitOpens (hU : SchemeIsIntegralCondition_3) : MvPolynomialTermMonomialIhaCases := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have haff : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' opensInProof_10 opensInProof_11 hDomain_2 using haff
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, IsUnitAt z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, hNsub, hNo, minpolyInProof_4⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | IsUnitAt z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | IsUnitAt z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (hNo.inter hUo)⟩,
      ⟨⟨hO y, opensInProof_11 y⟩, minpolyInProof_4, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : IsUnitAt z (c y / c z) := hNsub hz.2.1
    rw [powIdentity_1096 (s y) (c y) (c z) (m y) h1.1]
    exact mulNeZeroSubring hz.2.2 (powNeZeroSubring h1 _)
  choose W hyWImpl hWO hWV hIsUnitEqBy using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (hyWImpl y))
  have hdvd : ∀ y ∈ t, m y ∣ ∏ x ∈ t, m x := fun y hy => Finset.dvd_prod_of_mem m hy
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos (fun y _ => hm y), t.card,
    fun i => W (t.equivFin.symm i), fun i => V' (t.equivFin.symm i),
    fun i => s (t.equivFin.symm i) ^ ((∏ x ∈ t, m x) / m (t.equivFin.symm i)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ t, (W x : Set X) := by rw [ht]; trivial
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hzx
  · intro i
    have hi := hdvd _ (t.equivFin.symm i).2
    refine ⟨⟨_, hWO _⟩, hWV _, opensInProof_10 _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [powIdentity_526 (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (hDomain_2 _ hz)) _
    · rw [powIdentity_526 (hm _) hi]
      exact powNeZeroSubring (hIsUnitEqBy _ z hz) _

end opensInProof_12

theorem quantitativeInProof_14 : ArithmeticSmoothCurveCondition_52 := by
  intro _ hU
  exact hunitOpens hU

end Arithmetic.SmoothCurve.NodalFamilyLemmas
