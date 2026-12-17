import P.TranscendenceValuations.DualDerivationBases.MvPolynomialSubmoduleSubgroupData
set_option autoImplicit false

namespace UniformBoundedness.LamMatrixCondition
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ValuationHeightToolkit.SubSubmoduleCondition
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def PreperiodicUpToScalar (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem powIdentity_317 (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem PreperiodicUpToScalar.smul (h : PreperiodicUpToScalar K g y) {c : K} (hc : c ≠ 0) : PreperiodicUpToScalar K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [powIdentity_317 hg, powIdentity_317 hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem PreperiodicUpToScalar.eNNRealIdentity (h : PreperiodicUpToScalar K g y) : PreperiodicUpToScalar K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem PreperiodicUpToScalar.lift (h : PreperiodicUpToScalar K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    PreperiodicUpToScalar K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, powIdentity_317 hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, powIdentity_317 hg, he,
          smul_smul]⟩
  choose e e0 e1 using key
  have it : ∀ t, Z (g^[t] y) (g'^[t] w) := fun t => by
    induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun s : ℕ => (e s)⁻¹ ^ r • g'^[(p + 1) * s + m] w)
    (fun s => by
      have := scale _ _ _ (inv_ne_zero (e0 s)) (it ((p + 1) * s + m))
      rwa [e1, inv_smul_smul₀ (e0 s)] at this) (fin (g^[m] y))
  refine ⟨_, _, e b ^ r * (e a)⁻¹ ^ r, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 p.succ_pos) m, ?_⟩
  rw [← smul_smul, show _ • _ = _ • _ from h2, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (e0 b))]
end

theorem powIdentity_11 {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → subringInProof_4 M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : eNNRealIdentity F (c • y) = c ^ δ • eNNRealIdentity F y := funext fun j => mvPolynomialIdentity_19 (hF j) c y

variable {σ : UltrafilterTendstoAtTopRepData} {ι ι' : Type}

theorem starIffHyperfilter {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def mulEqDiagonal (y : ι → σ.Q) (i : σ.I) : ι → AlgebraicClosureCarrier := fun j => σ.rep (y j) i
def idealIdentity (u : σ.I → ι → AlgebraicClosureCarrier) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → AlgebraicClosureCarrier) : σ.Q)
theorem idealIdentityIdentity_15 [Finite ι] (u : σ.I → ι → AlgebraicClosureCarrier) : ∀ᶠ i in σ.U, mulEqDiagonal (idealIdentity u) i = u i :=
  (eventually_all.2 fun j => σ.repIdentity_4 fun i => u i j).mono fun _ h => funext h
theorem repIdentity_12 [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, mulEqDiagonal (c • y) i = σ.rep c i • mulEqDiagonal y i :=
  (eventually_all.2 fun j => σ.repIdentity c (y j)).mono fun _ h => funext h
def natDegreeEqQ (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → AlgebraicClosureCarrier) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def degreeOfEqMinpoly (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι AlgebraicClosureCarrier := MvPolynomial.map (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) (natDegreeEqQ P)
open Classical in
theorem coeffIdentity_338 (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (degreeOfEqMinpoly P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [degreeOfEqMinpoly, coeff_map, natDegreeEqQ]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem repEqCoeff (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (degreeOfEqMinpoly P i).coeff α :=
  (σ.repIff (P.coeff α)).mono fun i h => by
    rw [coeffIdentity_338]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem isHomogeneousInProof_77 {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (degreeOfEqMinpoly P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [coeffIdentity_338, if_pos e])
theorem repEqAeval_3 (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (mulEqDiagonal y i) (degreeOfEqMinpoly P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (natDegreeEqQ P) = P := by
    rw [natDegreeEqQ, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.aIdentity_12 _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (natDegreeEqQ P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.aIdentity_12 _] at e'
  exact (σ.repIdentity_5 e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => AlgebraicClosureCarrier) i) _ _)
theorem starGt [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → AlgebraicClosureCarrier) → (ι' → AlgebraicClosureCarrier) → Prop,
    ∀ v z, Γ ≤ colLeSpan σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (mulEqDiagonal v i) (mulEqDiagonal z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (degreeOfEqMinpoly g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.repIff_2 (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [repEqAeval_3 g (Sum.elim v z), σ.repEqZero_2] with i a b
  rw [a, b, show mulEqDiagonal (Sum.elim v z) i = Sum.elim (mulEqDiagonal v i) (mulEqDiagonal z i) from funext fun j => by cases j <;> rfl]

theorem isHomogeneousInProof (D : submoduleInProof_22 σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.repIff_2.2 (by
  filter_upwards [D.lim j α, σ.repEqZero_2] with i a b
  rw [a, b]; exact by_contra fun h => e (D.isHomogeneousInProof_7 i j h)))
theorem filterUpwardsEventuallyAllEq (D : submoduleInProof_22 σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, mulEqDiagonal (eNNRealIdentity D.F y) i = eNNRealIdentity (D.f i) (mulEqDiagonal y i) := by
  filter_upwards [eventually_all.2 fun j => repEqAeval_3 (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (repEqCoeff (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.isHomogeneousInProof_7 i j c)
  rw [c]; exact by_contra fun c => h (isHomogeneousInProof_77 (isHomogeneousInProof D j) i c)

def mapDomainEqDegree (t : σ.I → AlgebraicClosureCarrier ≃ₐ[ℚ] AlgebraicClosureCarrier) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → AlgebraicClosureCarrier) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.repEqOne.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.repEqZero_2.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.repIdentity a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.repIdentity_2 a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem rangeIff_3 {a : σ.Q} : SubmoduleMatrixCondition a ↔ ∀ τ ∈ Set.range (mapDomainEqDegree (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.aIdentity_12 a)
  · refine (starIffHyperfilter (φ := fun i (t : AlgebraicClosureCarrier ≃ₐ[ℚ] AlgebraicClosureCarrier) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.aIdentity_12 a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem cardEqPow (D : submoduleInProof_22 σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ colLeSpan σ.Q y)
    (h2 : ∀ᶠ i in σ.U, PreperiodicUpToScalar AlgebraicClosureCarrier (eNNRealIdentity (D.f i)) (mulEqDiagonal y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, SubmoduleMatrixCondition (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, aevalIdentity_33 D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, repIdentity_12 c y, σ.repIff c] with i a b d
  show PreperiodicUpToScalar AlgebraicClosureCarrier (eNNRealIdentity (D.f i)) (mulEqDiagonal (c • y) i)
  rw [b]; exact a.smul (powIdentity_11 (D.isHomogeneousInProof_7 i)) fun e => hc (d.1 e)

theorem idealEqLog : PtsTailGtCondition := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := ncardEqAlgebraMap D.I D.prime
  have e := idealAevalIffEq.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := polynomialIdentity_25 (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, cardEqPow D.tosubmoduleInProof_22 hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          rangeIff_3.2 fun τ hτ => by rw [map_mul, map_natCast, rangeIff_3.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((coeffEqAeval_5 G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := evalEqFderiv (Set.range (mapDomainEqDegree (σ := σ))) (Y := D.P) hδ topInProof_17 (by rw [e]; exact D.hom) hl (isHomogeneousInProof D.tosubmoduleInProof_22)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => rangeIff_3.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.adjoinLeSubmodule p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => rangeIff_3.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : submoduleInProof_22 σ := ⟨C.N, D.δ, D.two, fun i j => degreeOfEqMinpoly (C.G j) i, fun i j => isHomogeneousInProof_77 (C.isHomogeneousInProof_24 j) i, C.G, fun j α => repEqCoeff _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, hZImpl⟩ := starGt C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ colLeSpan σ.Q (Sum.elim (idealIdentity v) (idealIdentity z)) := fun v z h => (hZImpl _ _).2 (by
    filter_upwards [h, idealIdentityIdentity_15 v, idealIdentityIdentity_15 z] with i a b c
    rwa [b, c])
  have z1Impl := starIffHyperfilter (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (eNNRealIdentity (D.f i) u.1) (eNNRealIdentity (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(hZImpl _ _).1 (C.step _ _ (hZ' _ _ h)), filterUpwardsEventuallyAllEq D.tosubmoduleInProof_22 (idealIdentity fun i => (u i).1), filterUpwardsEventuallyAllEq E (idealIdentity fun i => (u i).2),
        idealIdentityIdentity_15 fun i => (u i).1, idealIdentityIdentity_15 fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have z2Impl := starIffHyperfilter (φ := fun i (u : _ × _ × AlgebraicClosureCarrier) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.repIdentity_4 fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.repIff c))).exists
      filter_upwards [(hZImpl _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        repIdentity_12 c (idealIdentity fun i => (u i).1), repIdentity_12 (c ^ C.r) (idealIdentity fun i => (u i).2.1), idealIdentityIdentity_15 fun i => (u i).1,
        idealIdentityIdentity_15 fun i => (u i).2.1, hc, σ.repIdentity_10 c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have powMemAddSubmonoid := starIffHyperfilter (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => idealIdentity fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (idealIdentity fun i => (u i).1))
      filter_upwards [idealIdentityIdentity_15 fun i => (u i).2 a, idealIdentityIdentity_15 fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (mulEqDiagonal · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.tendstoGtCompletion⟩
  · have a0 : eNNRealIdentity C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, cardEqPow E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      rangeIff_3.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, filterUpwardsEventuallyAllEq E y] with i a b
      exact b ▸ PreperiodicUpToScalar.eNNRealIdentity (powIdentity_11 (E.isHomogeneousInProof_7 i)) a
    · have := aevalIff_15.1 (hy.2.1 (C.twist τ hτ j l))
      have s := heightConjectureIffRoot τ τ (fun _ => rfl) fun i => rangeIff_3.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, a4Impl⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at a4Impl
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, a4Impl.2⟩, a2, fun j => rangeIff_3.2 fun τ hτ => a3 τ hτ j, ?_⟩, a4Impl.1⟩
    filter_upwards [hp.2.2.2, (hZImpl _ _).1 a1, z1Impl, z2Impl, powMemAddSubmonoid] with i b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow
    exact PreperiodicUpToScalar.lift (powIdentity_11 (D.isHomogeneousInProof_7 i)) b1Impl hδ (fun v z => b3Impl (v, z)) (fun v z c hc h => b4Impl (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => pointSubmoduleLePow (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) b2Impl

end
end UniformBoundedness.LamMatrixCondition
