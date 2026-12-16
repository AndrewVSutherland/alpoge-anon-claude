import P.SiegelThetaBounds.ThetaMapImages.Subalgebra
import P.SiegelThetaBounds.ThetaMapImages.AsIdealLeFinrank

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.SubringClassBasTheory
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem fMembership_5 {f : ℕ → ℕ} (k : ℕ) (h : hMap_9.PbImpl f) : hMap_9.PbImpl fun X => f X ^ k := SiegelModularVarieties.IntegralClosureBounds.PbImpl.pow k h
theorem valuationEqOne_18 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (mvPolynomialInProof_8 w) a = 0) : p.eval₂ (mvPolynomialInProof_8 fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, mvPolynomialInProof_8 w (p.coeff k) ∈ A := fun k => aevalMemAdjoin A hw _
  rw [← valueEqZero_2 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, algebraMapEqSum φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [algebraMapInProof_2 φ (m k) (pow_mem ha k), valuationEqUnder φ ha]; exact congrArg (· * _) (mvPolynomialIdentity_3 φ hw _).symm
theorem subringGt_7 (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ subringInProof_15 w) :
    val φ a ∈ subringInProof_15 fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := subringIffIsIntegralElem.1 h
  subringIffIsIntegralElem.2 ⟨p, m, valuationEqOne_18 φ hw ha e⟩
theorem unfoldIsUnitEq {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem isUnitInProof_7 {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem prodLeCard_4 {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem gramEqDet {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (hMap_9.PbImpl.const (Fintype.card ι)).mul (fMembership_5 (Finset.univ.sup c) hMap_9.PbImpl.idImpl)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 n2Impl using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, boundedDegree_13 (prodLeCard_4 fun i => boundedDegree_13 (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), n2Impl i⟩⟩

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : MatrixMvPolynomialCondition D.n ℝ}
abbrev elimMvPolynomial (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : MatrixMvPolynomialCondition D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ x)
theorem aevalIdentity_56 (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (mvPolynomialInProof_8 w)) (g := mvPolynomialInProof_8 fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [mvPolynomialInProof_8]) f
theorem spec (hm : MvPolynomialAevalCondition_10) (hz : IsIntegralSubgroupCondition C ζ) (Λ : Ls C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = elimMvPolynomial C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (prodEqMul : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = elimMvPolynomial C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.mapDomainEqDegree g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [aevalIdentity_56, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← valueEqZero_2 φ, ← z, mvPolynomialIdentity_3 φ (Sum.forall.2 ⟨m1, prodEqMul⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem evalIdentity_72 [IsAlgClosed K] (Λ : Ls C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = totalDegreeEqAeval (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), MonicNatDegreeCondition_2 q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (mvPolynomialInProof_8 u) (V a) = 0 := by
  obtain ⟨q, q1Impl, q2Impl⟩ := Λ.small c₀
  have e : j.comp (mvPolynomialInProof_8 u) = mvPolynomialInProof_8 (totalDegreeEqAeval (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvPolynomialInProof_8, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (mvPolynomialInProof_8 u))).mem_range_of_isRoot (q1Impl.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact q2Impl p hp p0 a)
  exact ⟨q, V, q1Impl, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact q2Impl p hp p0 a)⟩⟩
theorem aevalElimInr (Λ : Ls C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem evalBoundInProof_3 (hm : MvPolynomialAevalCondition_10) (spanBound : ValuationSubringVolumeCondition) (hz : IsIntegralSubgroupCondition C ζ) (m : ℕ) (G : subalgebraInProof_8 (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = elimMvPolynomial C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, Ls C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : subringInProof_12 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = elimMvPolynomial C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← aevalIdentity_56, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := evalEqZero_16 fun c => G.int (some (some c))
  obtain ⟨c2, spanBound⟩ := spanBound G.n
  have y := (hMap_9.PbImpl.idImpl.add (hMap_9.PbImpl.const c1)).add (hMap_9.PbImpl.const G.M)
  obtain ⟨e, he⟩ := (hMap_9.PbImpl.const G.M).add ((hMap_9.PbImpl.idImpl.mul hMap_9.PbImpl.idImpl).mul (fMembership_5 c2 (((hMap_9.PbImpl.const (m + 2)).add
    ((constGt_3 (constGt_3 y)).add (hMap_9.PbImpl.const 1))).add (fMembership_5 m (fMembership_5 2 (hMap_9.PbImpl.mul (fMembership_5 (Fintype.card (Fin (C.r 3)))
      ((hMap_9.PbImpl.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := evalIdentity_72 Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := powEquivSubmoduleMatrix G.bas (Y := Y + c1 + G.M) (natDegreeScaleRoots hq' (by omega)) (natDegreeScaleRoots hq (by omega)) G.pos
    (boundedDegree_13 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(HsImpl.existsArithmeticAbelianHeights i).mono (by omega) (powBoundInProof_73 _), intermediateFieldSubsetAdjoinMem _ i⟩) eq
  dsimp only at he
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ rtImpl Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have subIffIdeal : ∀ a, V a ∈ subringInProof_12 G.x := fun a => aMembership_10 (pow_pos G.pos (rtImpl Y')) (aMembership_6 (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : subringInProof_12 G.x →+* ℂ) a b, val φ (G.M ^ rtImpl Y' * (V a - V b)) = G.M ^ rtImpl Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [algebraMapInProof_2 φ (pow_mem (natCast_mem _ _) _) (sub_mem (subIffIdeal a) (subIffIdeal b)), valuationEqUnder φ (natCast_mem _ _), padicValNatIdentity,
      valuationBound_11 φ (subIffIdeal a) (subIffIdeal b)]
  have sp := fun x a b => spec (x := x) (A := subringInProof_12 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (rtImpl (rtImpl Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (subringInProof_15 G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ rtImpl Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : subringInProof_15 G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (spanBound G.K G.x (Fin m) (fun a => G.M ^ rtImpl Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => monoLeRfl ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((finrankLeCard_5 G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have pderivGt : ∀ (φ : subringInProof_12 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← mvPolynomialIdentity_3 φ G.aMembership, e, valueEqZero_2]
    obtain ⟨s, hs⟩ := aIdentity_48 hz.1 (b := val φ (G.ξ (some none))) (by
      have := pderivGt φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [aevalIdentity_56, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((unfoldIsUnitEq φ s.toRingHom _).trans hs) (pderivGt _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.aMembership _) subIffIdeal c
    by_contra! z
    refine ne (g.1.injective (aevalElimInr Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [unfoldIsUnitEq, unfoldIsUnitEq, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 n2Impl using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), boundedDegree_13 (spanLeCard_2 Nat.lt_two_pow_self.le (prodLeCard_4 n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.aMembership _) subIffIdeal c
  have matrixInProof_133 := isUnitInProof_7 (dvd_mul_right _ _) u
  have spanInProof_21 : ∀ y : subringInProof_15 G.x, val φ y ∈ O := fun y => aMemO.1 (subringGt_7 φ (aMembershipSubringMembershipMem _) (aMembership_6 y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.mNePolynomial i
    refine rMemOnePoint matrixInProof_133 ?_
    rw [← padicValNatIdentity φ, ← algebraMapInProof_2 φ (natCast_mem _ _) (aMembershipSubringMembershipMem _ i), ← hf]
    exact (mvPolynomialIdentity_3 φ G.aMembership f).symm ▸ aevalMemAdjoin O d f
  let ψ : subringInProof_15 G.x →+* O := (φ.comp (Subring.inclusion fun _ => aMembership_6)).codRestrict O fun y => valInProof φ (aMembership_6 y.2) ▸ spanInProof_21 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [valInProof φ (aMembership_6 y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (n2Impl (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, matrixInProof_133, one_pow, one_mul, hg, hg]
    simpa [Ls.mapDomainEqDegree] using h i))
  rw [SubringClass.coe_natCast, padicValNatIdentity] at this
  exact this.ne (isUnitInProof_7 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)

theorem vEqAlgebraicIndependent (mvPolynomialMemP : CardAlgebraicIndependentCondition) : ValuationCondition_20 := by
  intro eqn hm spanBound D C ζ hz m
  choose ℒ l1 l2Impl expLeNorm using fun w : Fin (C.r 3) × C.𝒯 3 => mvPolynomialEqRange mvPolynomialMemP hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = elimMvPolynomial C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := gramEqDet fun i : Σ w, ℒ w => evalBoundInProof_3 (c₀ := i.1.1) hm spanBound hz m i.2.1 (l2Impl _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((l2Impl _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((l2Impl _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = elimMvPolynomial C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := expLeNorm (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ x c)⁻¹ (elimMvPolynomial C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, n2Impl⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine n2Impl x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (isUnitInProof_7 n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (isIntegralIffPolynomial (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end PureShimura.H.SubringClassBasTheory
