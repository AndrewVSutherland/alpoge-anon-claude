import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank OverSpecOpensData)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {M L L' : ℕ} {α : FlipCondition D.n ℚ} {κ : FlipCondition D.n (expAevalIdentity p)}
  {y : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}

theorem singleIdentity_45 {a : MvPolynomialTotalDegreeCondition e L} {ξ E i f} (c : OverSpecOpensData a i f) (u : a.subringInProof_3 ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem mulIdentity_841 {a : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {ξ finiteIndexInProof E E' i f i' f'} (g : γ ∈ D.subMembership 3) (c : OverSpecOpensData a i f) (c' : OverSpecOpensData b i' f')
    (u : a.subringInProof_3 ξ y E) (u' : b.subringInProof_3 finiteIndexInProof (arithmeticAction γ y) E') (l l') : ξ (f l) * finiteIndexInProof (f' l') = ξ (f l') * finiteIndexInProof (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (yMembership_3 (subringMatrix_2 u)) _ (yMembership_3 (subringMatrix_2 u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * finiteIndexInProof (f' l') = ξ (f l') * finiteIndexInProof (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem normLeMax_3 (h3 : 3 < p) (l : 3 ∣ L) {a b : MvPolynomialTotalDegreeCondition e L} {ξ finiteIndexInProof Γ} (k : κ ∈ existsSingle D p 3) (t : ConstVarSaturationData e 0 a b κ α y ξ finiteIndexInProof Γ) :
    ∃ γ ∈ D.subMembership 3, α = algebraMapIffMul γ :=
  ratLog t.1 (Nat.coprime_one_left p) three_pos (c3Impl h3) (matrixMemExistsSingle t.1 (eqvInProof_5 three_pos (expSym_2 (monoOneDivisibility l t.2.1) (by
    rw [matrixIdentity_22]; exact k.2.1))))
theorem isOpenMemTarget (h3 : 3 < p) (c : M.Coprime p) {a : MvPolynomialTotalDegreeCondition e (3 * M)} {ξ finiteIndexInProof E E'} (g : γ ∈ D.subMembership 3) (u : a.subringInProof_3 ξ y E)
    (u' : a.subringInProof_3 finiteIndexInProof (arithmeticAction γ y) E') (n : rangeIoiDivisorsImage_2 ξ finiteIndexInProof) : γ ∈ D.subMembership (3 * M) ∧ ξ = finiteIndexInProof ∧ E' * idealEqFinrank (algebraMapIffMul γ) = E := by
  have g' := (((e.oneLtLog.towerImpl M 0 c).1 y y (matrixInProof_272 (subringMatrix_2 u))).2 γ g (matrixInProof_187 (aMemSpectrum u u' n))).1
  have v := subringInProof_75 g' u'
  obtain rfl := ((a.metricStrictBound ξ y E u y).1 (matrixInProof_272 (subringMatrix_2 u))).unique ⟨⟨E, u⟩, rangeIoiDivisorsImage_2.reflImpl⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, eIdentity_3 h3 (dvd_mul_right _ _) v u⟩
theorem subtypeMapMul {R : Type} [CommRing R] {ξ finiteIndexInProof : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - finiteIndexInProof s) : rangeIoiDivisorsImage_2 ξ finiteIndexInProof := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - finiteIndexInProof s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem sumDivisibility_2 (epImpl : EtaleIsNoetherianRingCondition) {a : MvPolynomialTotalDegreeCondition e L} (m : a ∈ e.𝒜 L) {i f} (c : OverSpecOpensData a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, etaleLam⟩ := e.matrixInProof_50.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := epImpl _ _ _ etaleLam
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (idealValuationSubring p T) x (PureShimura.FrobeniusLifts.atomBound x)
  have r : (Set.range fun j => Ideal.Quotient.mk (idealValuationSubring p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem sumDivisibility {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((mapDvdIsSaturatedDvd x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem detIdentityIsSeparable (epImpl : EtaleIsNoetherianRingCondition) (h3 : 3 < p) (c : M.Coprime p) {a : MvPolynomialTotalDegreeCondition e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.subMembership 3, ∀ ξ finiteIndexInProof y E E', a.subringInProof_3 ξ y E → a.subringInProof_3 finiteIndexInProof (arithmeticAction γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * finiteIndexInProof (u' l) ∨ γ ∈ D.subMembership (3 * M) ∧ ξ = finiteIndexInProof ∧ E' * idealEqFinrank (algebraMapIffMul γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.matrixInProof_50.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := sumDivisibility_2 epImpl m o
  refine ⟨n, u, u', h, fun γ g ξ finiteIndexInProof y E E' v v' => (sumDivisibility h (k _ ξ finiteIndexInProof fun j => ?_)).imp_right fun w => isOpenMemTarget h3 c g v v' (subtypeMapMul w)⟩
  have := mulIdentity_841 g o o v v' j i
  rw [singleIdentity_45 o v, singleIdentity_45 o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem totalDegreeEqAeval_2 (epImpl : EtaleIsNoetherianRingCondition) : PolynomialNatDegreeCondition := langSilvermanConjectureCanonical fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (isHausdorff pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ finiteIndexInProof Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := normLeMax_3 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, mulIdentity_841 g o o' u (arithmeticActionMulIdentity γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := detIdentityIsSeparable epImpl h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, SubfieldCoprimeCondition (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => isHausdorff pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ finiteIndexInProof Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := normLeMax_3 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ finiteIndexInProof y E E' o (arithmeticActionMulIdentity γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (gIdentity o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (expSym_2 (isSymmInProof t) (matrixInProof_200 g' mvPolynomialIsHomogeneous)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end PureShimura.PadicEtaleCharts
