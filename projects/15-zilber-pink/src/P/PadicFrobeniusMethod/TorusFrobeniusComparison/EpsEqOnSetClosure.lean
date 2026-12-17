import P.PadicFrobeniusMethod.TorusFrobeniusComparison.LangCommuteDiagonal
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.EpsMemSpanSingleton

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.X GMemOfEqOfMemTheory IsLocalRing
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open ChevalleyGroups (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : PadEtaleLamMvPolynomialMvPowerData p W m} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l}
theorem comapSubmoduleIdentity_7 (w : valuationSubringInProof_5 p W) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (el : IdealIsAdicCompleteCondition) {π} (a : MvPolynomialIsHomogeneousCondition U V π) (singleMembership : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.mvPowerSeries_2)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.mvPowerSeries_2, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((idealValuationSubring p W).comap y) (⨅ z ∈ 𝒪, (idealValuationSubring p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, valuationBound, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (mvPolynomialSubring p W m V w).2.2.1 𝔪 valuationBound
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((e3Impl p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ idealValuationSubring p W := le (e.ge (show y (f - U.j (y f)) ∈ idealValuationSubring p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.jjImpl z).trans sz) _] at this))
  exact ⟨z', (a.jjImpl z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem cenImpl (δ : ChevalleyGroups.Decompositions.StdIsUnitSepKaData H A) {π g : FlipCondition n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine ChevalleyGroups.Decompositions.submonoidOneIdentity (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [ChevalleyGroups.Decompositions.logBound_4, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.valuationBound_6 (ChevalleyGroups.singleIdentity_22 (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [ChevalleyGroups.ringHomEqSupport, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' M : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {c : MvPolynomialTotalDegreeCondition e L'} {θ : FlipCondition D.n ℚ}
  {y : MatrixMvPolynomialCondition D.n ℝ} {E : subringInProof_4 e}
theorem submoduleSystem_6 {S} (h : matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 S θ) : PIntegralAutomorphism D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((mvPolynomialIsHomogeneous (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.addGtCard.2.2.1)).symm).pow_left j, h⟩
theorem xIdentity_133 (eps : EtaleIsNoetherianRingCondition) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.subringInProof_3 x y E → a.subringInProof_3 x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.matrixInProof_50.fn L a ha
  obtain ⟨h, m, etaleLam⟩ := e.matrixInProof_50.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ etaleLam
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' hvImpl using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ idealValuationSubring p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (idealLeComap x (map_natCast x p ▸ maximalIdealMembership_2 e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← hvImpl]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => statement_eq_proof_type o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def SubgroupSubgroupOfCarrier (ξ : a.R →+* e.w.V) (θ : FlipCondition D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ Γ ∧ ∀ x y E, a.subringInProof_3 x y E → algebraicIndependentEqZero θ y = y → IsUnit (x ω) →
  E * idealEqFinrank θ = (Γ.map x).map e.w.V.subtype * E
theorem mulEqSubtype (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : FlipCondition e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * idealEqFinrank θ =
    (Γ.map x).map e.w.V.subtype * E) : E * idealEqFinrank θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, mulEqOne_18, oneIdentity_15,
    Matrix.one_mul]
namespace MatrixLogIsOfFinAddOrderCondition
variable (κ : MatrixLogIsOfFinAddOrderCondition e)
include κ
theorem deep (eps : EtaleIsNoetherianRingCondition) (i : matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 e.w 𝒞 y) {s : Set (FlipCondition D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.subringInProof_3 ξ y E ∧ ∀ θ ∈ s, SubgroupSubgroupOfCarrier a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.matrixInProof_50.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, countableMvPolynomial, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, optionEquivLeftEqPolynomial⟩ := κ.isUnitGtElim countableMvPolynomial ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ isAlgebraicValuation (isUnitOneSmul o₁)
    refine ⟨M', c', c, hc, ζ, E', optionEquivLeftEqPolynomial, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := xIdentity_133 eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, addMemIsUnitNonsingInvIff gi (isUnitOneSmul o₂), fun x y E o f z => mulEqSubtype g ?_⟩
      obtain ⟨E₂, w, w'⟩ := subringEqSubtype κ.submoduleSubgroup expLeNorm o₂ o
      have r := subringSubtype_2 κ.submoduleSubgroup expLeNorm o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', eIdentity_6 κ.submoduleSubgroup expLeNorm w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, addMemIsUnitNonsingInvIff gi (addMemIsUnitNonsingInvIff (aevalIdentity_7 b η) (isUnitOneSmul o₁)), fun x y E o f z => mulEqSubtype g (by
      rw [t _ _ _ (subringSubtype_2 κ.submoduleSubgroup expLeNorm o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem mulEqZero {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => maximalIdealMembership_2 e.toLoc (isUnit_of_dvd_unit (mapDvdIsSaturatedDvd e.ι d) h)
end MatrixLogIsOfFinAddOrderCondition

end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
