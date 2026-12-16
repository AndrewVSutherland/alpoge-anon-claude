import P.PureShimuraVarieties.SymplecticEmbeddings.Rules
import P.PureShimuraVarieties.SymplecticEmbeddings.Matrix2

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings.subgroupInProof_12
open Matrix BinaryPolynomialImpl
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 SubringIsHomogeneousOneData)
variable {g l : ℕ} [Fact l.Prime]

theorem subfieldMembership_7 {G : Set (matrixSymplecticGroup g ℚ_[l])} (h : ∀ x ∈ G, ringHomEqSupport x = -x) {x : matrixSymplecticGroup g ℚ_[l]} (m : x ∈ subfieldInProof G) : ringHomEqSupport x ∈ subfieldInProof G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, ringHomEqSupport x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := adjugateEqX (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [matrixInProof_181, h x m]⟩) m
    rwa [adjoinEqPow b]
  have k : ∀ {a b : matrixSymplecticGroup g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, ringHomEqSupport b * z * ringHomEqSupport a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [totalDegreeLeC, totalDegreeLeC, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨ringHomEqSupport x', a _ n.m, a _ n.m', by rw [← totalDegreeLeC, n.symm.i, singleEqDiagonal_2],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, ringHomEqSupport x ^ j = ringHomEqSupport (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, singleEqDiagonal_2]
    | succ j ih => rw [pow_succ, ih, pow_succ', totalDegreeLeC]
  rw [logDetEqMax, e, ringHomEqSupport, ← smul_mul_assoc, ← mul_smul_comm]
  exact diagonalIff (p j)
theorem xIdentity_116 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ subfieldInProof (Ψ '' G)) : ∃ a ∈ subfieldInProof G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, toLinearMapExistsLeftInverseOf Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem cardFactorial_17 (l1 : SiegelModularVarieties.coefficientNormImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (tendstoGtAtTop : SubmoduleMatrixCondition_6) (r1 : SubfieldSubringCondition_2) : SubfieldCardCondition_2 := fun D g =>
  ⟨(Fintype.card (idealMvPowerSeries_2 g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, inlInr_2, o⟩ := logHeightBound u.re.1.1.2.1 ((dimInProof_2 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (idealMvPowerSeries_2 g)).factorial_pos
  generalize (Fintype.card (idealMvPowerSeries_2 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (subgroupInProof_8 U ρ i m l), (N : ℚ_[l]) • x ∈ subringMatrix_5 l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (subgroupInProof_8 U ρ i m l ∪ subfieldInProof (subgroupInProof_8 U ρ i m l)), logDetEqMax s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := existsMatrix_9 (Algebra.adjoin ℚ_[l] (subgroupInProof_8 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd inlInr_2.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := subInProof_13.optionEquivLeftEqZero ⟨e, by rw [z.valuationLtIsAlgebraic m l m0]; exact ⟨_, _, d.toAffinePoint⟩, s, fun x h => by
      have := powIdentity_38 (padicIntMembership c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', z1Impl, z2Impl, powMemAddSubmonoid⟩ := mulEqPrime (fun l _ => Submonoid.closure (subgroupInProof_8 U ρ i m l ∪ {x ∈ subfieldInProof (subgroupInProof_8 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) inlInr_2) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact powIdentity_38 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact powIdentity_38 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := matrixMembership_6 z1Impl z2Impl
  have c := (l1 g).1 τ u.re.2.1
  have p : PrImpl y U ρ i (J (Fin g) ℚ) (SiegelModularVarieties.ofRealIdentity τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [idealSpanIdentity_8]; exact c.2.2.1, fun x h => (tendstoGtAtTop D g U ρ y τ u.re x h).2⟩, u.un, u.ofRealIdentity⟩
  obtain ⟨τ', -, u'⟩ := p.subfieldIdentity_3 E
  have q : ∀ (l : ℕ) [Fact l.Prime], subgroupInProof_8 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' subgroupInProof_8 U ρ i m l :=
    fun l _ => matrixIdentity_411 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ subgroupInProof_8 U ρ i m l, ringHomEqSupport x = -x := fun l _ x h =>
    iffMulNegEqNegOfAddEqZeroLeft.1 (matrixInProof_428 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := powMemAddSubmonoid l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← ringHomEqSupport, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := xIdentity_116 _ (E.inj _) h
    exact e _ _ x (powMemAddSubmonoid l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (powMemAddSubmonoid l _ (Submonoid.subset_closure (.inr ⟨subfieldMembership_7 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (idealSpan_2 ℂ A) (by rw [← E.map]; exact n))⟩

end PureShimura.SymplecticEmbeddings.subgroupInProof_12
