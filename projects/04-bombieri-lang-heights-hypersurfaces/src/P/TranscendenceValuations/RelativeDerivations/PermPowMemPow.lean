import P.TranscendenceValuations.ResidueMaps.PermIsAlgebraic
import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck

set_option autoImplicit false
noncomputable section
namespace UniformPoints.PowLePowRightNonemptyOfCardLeTheory.V
open IntermediateField GT ValuationHeightToolkit Set UniformBounds UniformBounds.NonemptyOfCardLeIsAlgebraicFieldTheory
open UniformPoints.W (ackIterateSuccApply Bd)
open Fintype (card)
theorem addNotMemInsert {τ : Type} [Fintype τ] (p : ℕ → Set τ → Prop) (h : ∀ i, p i ∅) : ∃ i ≤ card τ, ∃ A, p (i + 1) A ∧ ∀ a ∉ A, ¬ p i (insert a A) := by
  by_contra! q
  have : ∀ j ≤ card τ + 1, ∃ A : Set τ, A.ncard = j ∧ p (card τ + 1 - j) A := fun j l => by
    induction j with
    | zero => exact ⟨∅, ncard_empty _, h _⟩
    | succ j ih =>
      obtain ⟨A, e, a⟩ := ih (by omega)
      obtain ⟨b, n, c⟩ := q (card τ - j) (by omega) A (by rwa [show card τ - j + 1 = card τ + 1 - j by omega])
      exact ⟨_, by rw [ncard_insert_of_notMem n, e], by rwa [Nat.add_sub_add_right]⟩
  obtain ⟨A, e, -⟩ := this _ le_rfl
  have := ncard_le_card A
  rw [Nat.card_eq_fintype_card] at this
  omega
def casesZero (C : ℕ → ℕ) (m c N : ℕ) : ℕ := ((C N + 1) * m + m + (c * (C N + 1) + c)) * N
theorem sBound_6 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N : ℕ) : N ≤ casesZero C m c N := Nat.le_mul_of_pos_left _ (by omega)
theorem xLePow_2 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N i : ℕ) : N ≤ (casesZero C m c)^[i] N := Function.id_le_iterate_of_id_le (sBound_6 C h c) i N
theorem logHeightBound {P D V : ℕ → ℕ} (hP : ∀ s, P s ≤ ackIterateSuccApply 6 (100 ^ 1) s) (hD : ∀ s, D s ≤ ackIterateSuccApply 6 (100 ^ 1) s) (hV : ∀ s, V s ≤ ackIterateSuccApply 6 (100 ^ 1) s) {s q d m r i : ℕ} (h : q + d ≤ s) (m0 : 0 < m) (hm : m ≤ 2 ^ 2 ^ (d + 14))
    (hr : r ≤ D (s + m)) (hi : i ≤ q) : (casesZero (fun N => V (P (N * N) + P (N * N) * D (P (N * N) + N))) m ((s + q + 1) * m))^[i + 1] (s + m + (s + q + 1) * m + r + 4) * r ≤ ackIterateSuccApply 6 (100 ^ 3 * (s + 1)) s := by
  have a1 : Bd 6 4 s m := hm.trans (Bd.pow Bd.ackBound (Bd.pow Bd.ackBound (Bd.add Bd.subInProof_2 Bd.ackBound)))
  have a2 : Bd 6 5 s (s + m) := Bd.add Bd.subInProof_2 a1
  have a3 : Bd 6 107 s (s + m + (s + q + 1) * m + r + 4) := Bd.succImpl (Bd.add (Bd.add a2 (Bd.mul (Bd.succImpl (Bd.add Bd.subInProof_2 Bd.subInProof_2)) a1)).mono (hr.trans (Bd.eNNRealIdentity (hD _) a2)))
  generalize (s + q + 1) * m = c at a3 ⊢
  generalize e : casesZero _ m c = f
  have a4Impl := fun i => e ▸ xLePow_2 _ m0 c (s + m + c + r + 4) i
  have ackBound_2 := Bd.eNNRealIdentity (Bd.oInclusion (k := 6) (j := 400) (fun i => f^[i] (s + m + c + r + 4)) (fun i => by
    have := a4Impl i
    rw [Function.iterate_succ_apply']
    generalize f^[i] _ = N at this ⊢
    have b1Impl : Bd 6 101 N (P (N * N)) := Bd.eNNRealIdentity (hP _) (Bd.mul (j := 0) Bd.subInProof_2 Bd.subInProof_2)
    have b2Impl : Bd 6 202 N (D (P (N * N) + N)) := Bd.eNNRealIdentity (hD _) (Bd.add b1Impl Bd.subInProof_2)
    have b3Impl : Bd 6 305 N (V (P (N * N) + P (N * N) * D (P (N * N) + N)) + 1) := Bd.succImpl (Bd.eNNRealIdentity (hV _) (Bd.add (j := 203) b1Impl.mono (Bd.mul b1Impl.mono b2Impl)))
    exact e ▸ (Bd.mul (Bd.add (Bd.add (Bd.mul b3Impl Bd.subInProof_2) Bd.subInProof_2) (Bd.add (Bd.mul Bd.subInProof_2 b3Impl) Bd.subInProof_2)) Bd.subInProof_2).mono) (i + 1)) a3
  exact (Bd.mul ackBound_2 (le_trans (by have := a4Impl (i + 1); omega) ackBound_2)).mono (by omega)
section
variable {F B L σ ι : Type} [Field F] [Field B] [Field L] [Algebra F B]
theorem finrankLeMinpoly {U : Submodule F B} (f : U.FG) {r : ℕ} {ψ : Fin r → B} (li : LinearIndependent F ψ) (h : ∀ i, ψ i ∈ U) : r ≤ Module.finrank F U := by
  have := Module.Finite.iff_fg.2 f
  simpa using (LinearIndependent.of_comp U.subtype (v := fun i => (⟨ψ i, h i⟩ : U)) li).fintype_card_le_finrank
theorem mNePolynomial {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {p : MvPolynomial σ F} {C : ℕ} (d : p.totalDegree ≤ C) : MvPolynomial.aeval u p ∈ U ^ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α a => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (pow_le_pow_right' (Submodule.one_le.2 h1) ((MvPolynomial.le_totalDegree a).trans d) ?_)
  rw [Finsupp.sum]
  induction α.support using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (h i) _) ih
theorem comapIffValuation_3 (α : B →+* L) (O : ValuationSubring L) {a b : B} (h : (O.comap α).valuation a ≤ (O.comap α).valuation b) : O.valuation (α a) ≤ O.valuation (α b) :=
  let ⟨c, e⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h; (O.valuation_le_iff _ _).2 ⟨⟨α c, c.2⟩, (map_mul α _ _).symm.trans (congrArg α e)⟩
theorem evalDistinct {K' : Type} [Field K'] [Algebra K' L] (β : F →+* K') (α : B →+* L) (h : ∀ a, algebraMap K' L (β a) = α (algebraMap F B a)) {θ : B} :
    (adjoin F {θ} = ⊤ → ∀ x, α x ∈ adjoin K' {α θ}) ∧ ∀ (O : ValuationSubring L) χ, Et (O.comap α) θ χ → Et O (α θ) (χ.map β) := by
  have ev : ∀ (p : Polynomial F) (x : B), α (Polynomial.aeval x p) = Polynomial.aeval (α x) (p.map β) := fun p x => Polynomial.map_aeval_eq_aeval_map (RingHom.ext h) p x
  refine ⟨fun e x => (adjoin_le_subfield F {θ} (K := (adjoin K' {α θ}).toSubfield.comap α) (range_subset_iff.2 fun c => ?_) (singleton_subset_iff.2 (mem_adjoin_simple_self _ _))) (e.ge trivial),
    fun O χ ⟨a, b, c, d⟩ => ⟨a.map β, by rw [← ev, b, map_zero], fun n => by rw [Polynomial.coeff_map, h]; exact c n, ?_⟩⟩
  · exact show α _ ∈ adjoin K' {α θ} from h c ▸ IntermediateField.algebraMap_mem _ _
  · rw [Polynomial.derivative_map, ← ev, ← O.valuation.map_one, ← α.map_one]
    exact le_antisymm (comapIffValuation_3 α O (d.trans (map_one _).symm).le) (comapIffValuation_3 α O (d.trans (map_one _).symm).ge)
variable (F) in
def evalFinrankIdentity [Fintype σ] [Fintype ι] (u : σ → B) (b : ι → B) (C : ℕ) : Prop := ∃ (p : MvPolynomial σ F) (θ φ : B) (χ : Polynomial (adjoin F (range u))), MvPolynomial.aeval u p ≠ 0 ∧ p.totalDegree ≤ C ∧
  adjoin (adjoin F (range u)) {θ} = ⊤ ∧ φ ≠ 0 ∧ ∀ O, Over F O → O.valuation φ * ht b O ≤ ht u O ^ C ∧ ((∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → Et O θ χ)
theorem relativeInequalityAtValuation {Λ P Q : Type} [Algebra F L] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ}
    (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) {f v : Λ ⊕ Fin (c * C + c) → L} (v0 : ∀ l, v l ≠ 0) (h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = f l * v l)
    {G : L} {h : O.ValueGroup} (g1 : BoundedByJacobianPower D O m G (h ^ c)) (g2 : ∀ q, BoundedByJacobianPower D O m (G * x q) (h ^ c)) (continuousLinearMapInProof : ∀ π : _ → P, BoundedByJacobianPower D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ O.valuation (v (.inr l))) : BoundedByJacobianPower D O (C * m + m) (G ^ C * (∏ l, f l) * G) (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹ := by
  obtain ⟨u, hu, u0, euImpl⟩ := valuationDistinct x O
  have h1 : BoundedByJacobianPower D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  choose f' hf' efImpl using h2
  have h3 : BoundedByJacobianPower D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := powLeSubmodule (o := o) le_rfl C (detEqFromCols α ρ G (submoduleInProof_104 D m (h ^ c) F o) continuousLinearMapInProof C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, euImpl, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine comapIffValuation_5 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (v0 _))
    have := Finset.pow_card_le_prod Finset.univ (fun l => O.valuation (v (.inr l))) _ fun l _ => hb l
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => efImpl l, prodIdentity_40 _ _ _ u0 v0] at h4
theorem ackMembership [Algebra F L] [Fintype σ] [Fintype ι] {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {b : ι → B} {C : ℕ} {f φ : B} (pairIdentity : f ≠ 0) (hf : f ∈ U ^ C) (toOverBaseChange : φ ≠ 0)
    (α : B →ₐ[F] L) {O : ValuationSubring L} {w : Option σ → L} (e : ∀ a, w a = α (a.elim f⁻¹ u)) {b' : ι → L} (e' : ∀ i, α (b i) = b' i)
    (d : (O.comap (α : B →+* L)).valuation φ * ht b _ ≤ ht u _ ^ C) : (∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α f * v) ∧ O.valuation v = ht w O) ∧
      ∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α φ * v) ∧ ht b' O ≤ O.valuation v := by
  have m : ∀ a ∈ U ^ C, ∀ b ∈ U, a * b ∈ U ^ (C + 1) := fun a p b q => pow_succ U C ▸ Submodule.mul_mem_mul p q
  constructor
  · obtain ⟨v, hvImpl, v0, ev⟩ := valuationDistinct w O
    refine ⟨v, v0, ?_, ev⟩
    rcases hvImpl with rfl | ⟨_ | a, rfl⟩
    · exact ⟨_, m _ hf _ h1, by rw [map_mul, map_one]⟩
    · exact ⟨_, Submodule.pow_mem_pow _ h1 _, by rw [e, ← map_mul, one_pow]; exact congrArg α (mul_inv_cancel₀ pairIdentity).symm⟩
    · exact ⟨_, m _ hf _ (h a), by rw [map_mul, e]; rfl⟩
  · obtain ⟨v, hvImpl, v0, ev⟩ := valuationDistinct u (O.comap (α : B →+* L))
    have q : ∀ a, (O.comap (α : B →+* L)).valuation a ≤ ht b _ → O.valuation (α a) ≤ O.valuation (α (v ^ C / φ)) := fun a q => comapIffValuation_3 (α : B →+* L) O (by
      rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 toOverBaseChange), map_pow, ev, mul_comm]
      exact (mul_le_mul' le_rfl q).trans d)
    refine ⟨α (v ^ C / φ), (map_ne_zero α).2 (div_ne_zero (pow_ne_zero _ v0) toOverBaseChange), ⟨_, m _ (Submodule.pow_mem_pow _ (show v ∈ U from ?_) _) _ h1, by rw [← map_mul, mul_div_cancel₀ _ toOverBaseChange, mul_one]⟩,
      heightLogHeight (by simpa using q 1 ((map_one _).trans_le (oneBound_2 _ _))) fun i => e' i ▸ q _ (heightBound _ _ i)⟩
    rcases hvImpl with rfl | ⟨a, rfl⟩
    exacts [h1, h a]
end
set_option maxHeartbeats 400000 in
theorem rangeEqIdeal (hP : NumberFieldSubfieldCondition) (hD : IntermediateFieldIsAlgClosed) (hC : ColIdentityCardCondition) {F Ω R B σ₀ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Fintype σ₀] (submoduleZMod_10 : IntermediateFieldCharZeroCondition Ω R) (ge : NumberFieldHeightOneSpectrum Ω R) {r : ℕ} {ψ : Fin r → R} (bi : IsHomogeneousBindCondition Ω ψ)
    {m l s C : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : PadicAlgClCondition j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) {u : σ₀ → B}
    (hu : ∀ i, ∃ π : Equiv.Perm _, colIdentity ψ (j ∘ π) / colIdentity ψ j = u i) (bkImpl : evalFinrankIdentity F u (algebraMap Ω B ∘ b) C) :
    CharZeroCondition_3 F Ω R (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → subringInProof_4 z D → (∀ π : Equiv.Perm _, TwoFamGenSymData D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • colIdentity ψ (ι ∘ π))) → GeneralType F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  intro L _ _ _ _ ι permInProof_14 σ _ _ z D g g0Impl isHomogeneousIdentity hg
  obtain ⟨j0Impl, -⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi _ B j pj
  obtain ⟨p, θ, φ, χ, pairIdentity, dp, hAdjoinEqTopUnique, toOverBaseChange, bkImpl⟩ := bkImpl
  have h1 : (1 : B) ∈ Submodule.span F (range fun π : Equiv.Perm (Fin s × Fin r) => colIdentity ψ (j ∘ π) / colIdentity ψ j) := Submodule.subset_span ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self j0Impl]⟩
  have h2 := fun i => Submodule.subset_span (R := F) (mem_range.2 (hu i))
  have le : adjoin F (range u) ≤ Φ F ψ j := adjoin.mono _ _ _ (range_subset_iff.2 hu)
  have pos : 0 < (C + 1) * m + m := Nat.add_pos_right _ hm
  obtain ⟨b0Impl, -⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi _ L ι permInProof_14
  choose α β hα cα hβ using algebraMapIdentity_18 (F := F) hP hC submoduleZMod_10 ge bi pj permInProof_14
  have im := fun l => evalDistinct ((β l).comp (IntermediateField.inclusion le).toRingHom) (α l : B →+* L) (fun a => hβ l (IntermediateField.inclusion le a)) (θ := θ)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC submoduleZMod_10 ge bi hs permInProof_14 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp ((im l).1 hAdjoinEqTopUnique (j i a))
  have pMemIdeal : ∀ l {O}, Over F O → Over F (O.comap (α l : B →+* L)) := fun l O o a => show α l _ ∈ O from (α l).commutes a ▸ o a
  have a0 : IsIntegral (Φ F ψ ι) ((α (.inl ⟨0, pos⟩) : B →+* L) θ) := (al.isAlgebraic θ).isIntegral.map_of_comp_eq (β _) _ (RingHom.ext (hβ _))
  have submoduleSubfield_32 := isAlgebraicInProof_59 (top _) (minpoly.monic a0) (minpoly.aeval _ _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = colIdentity ψ (ι ∘ π) / colIdentity ψ ι :=
    ⟨fun π => ⟨colIdentity ψ (ι ∘ π) / colIdentity ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have matrixInProof_30 : adjoin F (range x) = ⊤ := adjoinEqTop_11 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  obtain ⟨w, hw⟩ : ∃ w : Option σ₀ → Φ F ψ j, ∀ a, algebraMap _ B (w a) = a.elim (MvPolynomial.aeval u p)⁻¹ u := ⟨fun a => a.elim
    ⟨_, le (inv_mem (algebra_adjoin_le_adjoin F _ ((Algebra.adjoin_range_eq_range_aeval F u).ge ⟨p, rfl⟩)))⟩ fun i => ⟨_, le (subset_adjoin _ _ ⟨i, rfl⟩)⟩, fun a => by cases a <;> rfl⟩
  have vAddRingChar : ∀ l a, algebraMap _ L (β l (w a)) = α l (a.elim (MvPolynomial.aeval u p)⁻¹ u) := fun l a => (hβ l _).trans (congrArg (α l) (hw a))
  have EvalEvalCondition : g • colIdentity ψ ι ≠ 0 := smul_ne_zero g0Impl b0Impl
  have submonoidInProof : (g • colIdentity ψ ι) ^ (C + 1) * (∏ l, α l (l.elim (fun _ => MvPolynomial.aeval u p) fun _ => φ)) * (g • colIdentity ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ EvalEvalCondition) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 (by cases l; exacts [pairIdentity, toOverBaseChange]))) EvalEvalCondition
  refine ⟨hD F (Φ F ψ ι) L σ _ _ z D x _ (fun l a => β (.inl l) (w a)) _ isHomogeneousIdentity (isAlgebraicAdjoin_14 matrixInProof_30) submoduleSubfield_32 pos submonoidInProof (fun l => ⟨_, _, top _, fun O o h => (im (.inl l)).2 O χ ?_⟩) fun O o => ?_, submoduleSubfield_32⟩
  · have h : ∀ a : Option σ₀, a.elim (MvPolynomial.aeval u p)⁻¹ u ∈ O.comap (α (.inl l) : B →+* L) := fun a => show α _ _ ∈ O from vAddRingChar _ a ▸ h a
    have o := pMemIdeal (.inl l) o
    generalize O.comap (α (.inl l) : B →+* L) = O at h o ⊢
    refine (bkImpl O o).2 (fun i => h (some i)) (le_antisymm ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => o _) fun i => h (some i))) ?_)
    have := (O.valuation_le_one_iff _).2 (h none)
    rwa [Option.elim, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 pairIdentity)] at this
  have h0 : ∀ π : Equiv.Perm _, BoundedByJacobianPower D O m (g • colIdentity ψ ι * (colIdentity ψ (ι ∘ π) / colIdentity ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ b0Impl]
    exact hg π O o
  have h3 : BoundedByJacobianPower D O m (g • colIdentity ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  have q := fun l => ackMembership h1 h2 pairIdentity (mNePolynomial h1 h2 dp) toOverBaseChange (α l) (w := algebraMap _ L ∘ fun a => β l (w a)) (vAddRingChar l) (b' := algebraMap Ω L ∘ b) (fun i => cα l (b i)) (bkImpl _ (pMemIdeal l o.2)).1
  choose v v0 v1 v2 using fun l => (q (.inl l)).1
  choose v' finsuppStrictBound w1Impl w2Impl using fun l => (q (.inr l)).2
  simp only [← v2]
  exact relativeInequalityAtValuation o.2 α _ (algebraMap _ L ∘ x) (v := Sum.elim v v') (Sum.forall.2 ⟨v0, finsuppStrictBound⟩) (Sum.forall.2 ⟨v1, w1Impl⟩) h3
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [prodIdentity_2 α hα π]; exact h0 _) w2Impl
theorem fin (hF : MatrixIsHomogeneousCondition) (hR : MvPolynomialCardCondition) (hP : NumberFieldSubfieldCondition) (hD : IntermediateFieldIsAlgClosed) (hN : AlgebraicIndependentAdjoinCondition_3) (hC : ColIdentityCardCondition) {k Ω R τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} (permInProof_13 : IntermediateFieldCharZeroCondition k Ω) (tb : IsTranscendenceBasis k t) (submoduleZMod_10 : IntermediateFieldCharZeroCondition Ω R) (ty : IsTranscendenceBasis Ω y) (ge : NumberFieldHeightOneSpectrum Ω R)
    {m c r l N₀ : ℕ} (hm : 0 < m) {b : Fin l → Ω} (prodEvalIdentity : range b ⊆ range t) {ψ : Fin r → R} (bi : IsHomogeneousBindCondition Ω ψ)
    (hb : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), CharZeroCondition_3 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => ValuationCondition k t y ι m c b (g • colIdentity ψ ι)) (h4 : 4 ≤ N₀) (C : ℕ → ℕ)
    (hB : ∀ N ≥ N₀, ∀ (A : Set τ) [Fintype ↥Aᶜ] (F : IntermediateField k Ω), F = adjoin k (t '' A) → CharZeroCondition_3 F Ω R (Fin N × Fin r) fun B _ _ _ _ j => let z := Z (fun i : ↥Aᶜ => t i) y j
      Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B ∧ ∀ D, subringInProof_4 (k := F) z D → ∀ u : ↥Aᶜ ⊕ (Fin N × Fin r) × κ → B, IsTranscendenceBasis F u →
        (∀ i, ∃ g g', TwoFamGenSymData D m (fun O => ht z O ^ c) g ∧ TwoFamGenSymData D m (fun O => ht z O ^ c) g' ∧ g / g' = u i) → evalFinrankIdentity F u z (C N)) :
    ∃ i ≤ card τ, CharZeroCondition_3 k Ω R (Fin ((casesZero C m c)^[i + 1] N₀ * r)) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  classical
  have := zeroLocusGt k Ω
  obtain ⟨i, hi, A, valuationBound, aevalEqZero⟩ := addNotMemInsert (fun i A => ∀ (Λ : Type) [Fintype Λ], card Λ ≤ (casesZero C m c)^[i] N₀ → CharZeroCondition_3 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ k ψ ι) (algebraMap Ω L ∘ t) A)
    fun _ Λ _ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  refine ⟨i, hi, ?_⟩
  have h5 := xLePow_2 C hm c N₀ i
  rw [Function.iterate_succ_apply'] at valuationBound ⊢
  generalize (casesZero C m c)^[i] N₀ = N at valuationBound aevalEqZero h5
  obtain ⟨F, n, s, e, hs, top, rangeInclusion_2, isTranscendenceBasisInProof_33⟩ := aevalEqRange tb A
  have iooCarrier : F = adjoin k (t '' A) := by
    rw [← F.lift_top, ← top, lift_adjoin, ← range_comp, image_eq_range, ← e.surjective.range_comp]
    exact congrArg (adjoin k <| range ·) (funext hs)
  have := zeroLocusGt k F
  have tA : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have finrankEqLinearMap : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := tA L i hi
    exact isAlgebraicInProof_2 (ha ▸ E.algebraMap_mem a)
  have equivFinInProof : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], CharZeroCondition_3 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => ∃ g ≠ (0 : Ω), ∃ D, subringInProof_4 (k := F) (Z (fun i : ↥Aᶜ => t i) y ι) D ∧
      ∀ π : Equiv.Perm _, TwoFamGenSymData D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • colIdentity ψ (ι ∘ π)) := fun Λ _ _ L _ _ _ _ ι permInProof_14 => by
    obtain ⟨g, g0Impl, hg⟩ := hb Λ
    obtain ⟨fL, -, -, hEvalEqBy, -⟩ := hP.2 Ω R submoduleZMod_10 ge L _ ι permInProof_14
    have mvPolynomialEval_2 : IntermediateFieldCharZeroCondition k L := IntermediateFieldCharZeroCondition.trans permInProof_13 fL
    obtain ⟨D', hTopInProof_45, -⟩ := (hF F L (IntermediateFieldCharZeroCondition.top F mvPolynomialEval_2) _ (Z (fun i : ↥Aᶜ => t i) y ι) (isTranscendenceBasisElim isTranscendenceBasisInProof_33 (hEvalEqBy κ y ty))).1
    refine ⟨g, g0Impl, D', hTopInProof_45, fun π O o => ?_⟩
    obtain ⟨-, -, -, hSubfieldIdentity_8, -⟩ := hP.2 Ω R submoduleZMod_10 ge L _ (ι ∘ π) (iSupCompFieldRange permInProof_14 π)
    obtain ⟨D₁, f₁, -⟩ := (hF k L mvPolynomialEval_2 _ (Z t y (ι ∘ π)) (isTranscendenceBasisElim tb (hSubfieldIdentity_8 κ y ty))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact tA L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR k F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact hTopInProof_45) e2).2 O o _ _ _).1 (hg L _ (iSupCompFieldRange permInProof_14 π) D₁ f₁ O o.transitionMapImpl)
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R submoduleZMod_10 (Fin N × Fin r)
  obtain ⟨j0Impl, le, -⟩ := hC F Ω R submoduleZMod_10 ge r ψ bi (Fin N) B j pj
  have ev : ∀ i, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact finrankEqLinearMap B _ i hi
    refine by_contra fun q => aevalEqZero i hi fun Λ _ hs L _ _ _ _ ι permInProof_14 => by_contra fun nd => q ?_
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin N × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin N]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, lieInProof_7⟩ := hP.2 Ω R submoduleZMod_10 ge L _ ι permInProof_14
    obtain ⟨α, hα⟩ := lieInProof_7 B _ j ε pj
    have n1 : IsAlgebraic (adjoin (Φ k ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨valuationBound Λ (hs.trans (sBound_6 C hm c N)) L ι permInProof_14, h⟩))
    have a1 : ∀ a : Φ k ψ ι, IsAlgebraic (Φ F ψ j) ((α : L →+* B) (algebraMap _ L a)) := fun a =>
      isAlgebraicInProof_2 (le Λ ε (comapAdjoinLeIffMem ψ (α.restrictScalars F) (j' := j ∘ ε) hα a (lamBound_34 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ j) ((α : L →+* B) a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i'))).mpr (finrankEqLinearMap B _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i))).mp (isAlgebraicInProof_32 (α : L →+* B) a1 a2 n1)
  obtain ⟨a4Impl, hB⟩ := hB N h5 A F iooCarrier B j pj
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : k, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap k Ω d)) := fun d => isAlgebraicInProof_2 ((Φ F ψ j).algebraMap_mem (algebraMap k F d))
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => isAlgebraicInProof_32 (algebraMap Ω B) a1 (forall_mem_range.2 ev) (tb.isAlgebraic_field.isAlgebraic a)
    exact ⟨fun x => isAlgebraicInProof_32 (RingHom.id B) a3 (fun x hx => isAlgebraicInProof_2 hx) (a4Impl.isAlgebraic x)⟩
  obtain ⟨g, g0Impl, D, mvPolynomialLam, hg⟩ := by
    letI := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
    exact @equivFinInProof (Fin N) _ _ B _ _ _ (.of_algebraMap_eq fun _ => rfl) j pj
  have hz : ∀ O, Over F O → ht (algebraMap Ω B ∘ b) O ≤ ht (Z (fun i : ↥Aᶜ => t i) y j) O := fun O o => heightLogHeight (oneBound_2 _ _) fun a => by
    obtain ⟨i, e⟩ := prodEvalIdentity ⟨a, rfl⟩
    rw [Function.comp_apply, ← e]
    by_cases hi : i ∈ A
    · obtain ⟨d, e⟩ := tA B i hi
      exact ((O.valuation_le_one_iff _).2 (e ▸ o d)).trans (oneBound_2 _ _)
    · exact heightBound (Z (fun i : ↥Aᶜ => t i) y j) O (.inl ⟨i, hi⟩)
  have := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨S, hS, mvPowerSeries_4⟩ := exists_isTranscendenceBasis_subset (R := F) (range fun π : Equiv.Perm (Fin N × Fin r) => colIdentity ψ (j ∘ π) / colIdentity ψ j)
  obtain ⟨η⟩ := Cardinal.eq.1 (mvPolynomialLam.tb.cardinalMk_eq mvPowerSeries_4)
  have hu := fun i => hS (η i).2
  have hg' := fun π O (o : KillKillData F O) => (hg π O o).mono (pow_le_pow_left' (hz O o.2) c)
  obtain ⟨p, θ, φ, χ, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := hB D mvPolynomialLam _ (mvPowerSeries_4.comp_equiv η) fun i => let ⟨π, e⟩ := hu i; ⟨_, _, hg' π, hg' 1, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 g0Impl)]; exact e⟩
  have aevalEqZero := rangeEqIdeal hP hD hC submoduleZMod_10 ge bi c hm b (h4.trans h5) j pj al hu ⟨p, θ, φ, χ, b1Impl, b2Impl, b3Impl, b4Impl, fun O o => ⟨(mul_le_mul' le_rfl (hz O o)).trans (pointSubmoduleLePow O o).1, (pointSubmoduleLePow O o).2⟩⟩
  intro L _ _ _ _ ι₀ p₀
  have cd : card ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) = casesZero C m c N := by simp [casesZero]
  obtain ⟨ι, permInProof_14⟩ : ∃ ι : ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) × Fin r → R →ₐ[Ω] L, PadicAlgClCondition ι :=
    ⟨_, iSupCompFieldRange p₀ (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, cd, Fintype.card_fin]))⟩
  obtain ⟨g, g0Impl, D', hTopInProof_45, hg⟩ := equivFinInProof _ L ι permInProof_14
  have aevalEqZero := aevalEqZero L ι permInProof_14
  obtain ⟨g1, g2⟩ := @aevalEqZero _ (_) (_) _ D' g g0Impl hTopInProof_45 hg
  have algebraicIndependentElim : AlgebraicIndependent (Φ k ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (valuationBound _ cd.le L ι permInProof_14) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := vEqAlgebraicIndependent (W := Φ k ψ ι) (E := Φ F ψ ι) rfl rfl rangeInclusion_2 algebraicIndependentElim
  refine ⟨Φ k ψ ι, hN k F (Φ F ψ ι) (Φ k ψ ι) φ n s rangeInclusion_2.1 top (intermediateFieldInProof_53 (E := Φ k ψ ι) rfl) ⟨mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => isAlgebraicInProof_2 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => colIdentity ψ (ι ∘ π) / colIdentity ψ ι, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => isAlgebraicInProof_2 (subset_adjoin Ω _ (subset_adjoin k _ h))
  exact isAlgebraicInProof_32 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end UniformPoints.PowLePowRightNonemptyOfCardLeTheory.V
