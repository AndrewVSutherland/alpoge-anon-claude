module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution.TruncateFunOutCoeffOutTheory
open Arithmetic.WittVectorMethod.BlowupSubstitution
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary
open scoped TensorProduct

section weights
variable {σ τ R : Type} [CommRing R]

theorem finsuppIdentity_6 (w : τ → ℕ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f a) = Finsupp.weight (w ∘ f) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem monomialInProof_2 {w : σ → ℕ} {N : ℕ} {a : σ →₀ ℕ} (h : Finsupp.weight w a ≤ N) (c : R) :
    PolynomialCondition w N (monomial a c) := fun b hb => by
  classical
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  exact h

theorem renameInProof {w : τ → ℕ} (f : σ → τ) {N : ℕ} {P : MvPolynomial σ R} (h : PolynomialCondition (w ∘ f) N P) :
    PolynomialCondition w N (rename f P) := by
  rw [P.as_sum, map_sum]
  refine PolynomialCondition.mprInProof fun b hb => ?_
  rw [rename_monomial]
  exact monomialInProof_2 (by rw [finsuppIdentity_6]; exact h b hb) _

theorem finsuppWeightApplyMap (P : MvPolynomial σ R) : PolynomialCondition (0 : σ → ℕ) 0 P := fun a _ => by
  simp [Finsupp.weight_apply]

theorem leTotalDegreeFinsuppMap {D : ℕ} {P : MvPolynomial σ R} (h : P.totalDegree ≤ D) :
    PolynomialCondition (1 : σ → ℕ) D P := fun b hb => by
  have := (le_totalDegree hb).trans h
  simpa [Finsupp.weight_apply] using this
theorem mvPolynomialLeTotalDegree {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (P.map f).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)

end weights

section lift
variable {K : Type} [Field K] {R G τ : Type} [CommRing R] [Algebra K R]

theorem aevalEqEval_21 (gen : G → R) (D κ : ℕ) (w : τ → ℕ) (subalgebraEnd_3 : MvPolynomial τ R)
    (hc : ∀ a, subalgebraEnd_3.coeff a ∈ (restrictTotalDegree G K D).map (aeval gen).toLinearMap) (hw : PolynomialCondition w κ subalgebraEnd_3) :
    ∃ R' : MvPolynomial (G ⊕ τ) K, PolynomialCondition (Sum.elim 1 0) D R' ∧ PolynomialCondition (Sum.elim 0 w) κ R' ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (y : τ → A),
        aeval (Sum.elim (fun x => f (gen x)) y) R' = eval₂ f.toRingHom y subalgebraEnd_3 := by
  choose L hL hLe using fun a => Submodule.mem_map.1 (hc a)
  refine ⟨∑ a ∈ subalgebraEnd_3.support, rename Sum.inl (L a) * rename Sum.inr (monomial a 1), ?_, ?_, ?_⟩
  · refine PolynomialCondition.mprInProof fun a _ => ?_
    have h1 : PolynomialCondition (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inl) D (L a) := by
      rw [Sum.elim_comp_inl]
      exact leTotalDegreeFinsuppMap ((mem_restrictTotalDegree _ _ _).1 (hL a))
    have h2 : PolynomialCondition (Sum.elim (1 : G → ℕ) (0 : τ → ℕ) ∘ Sum.inr) 0 (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact finsuppWeightApplyMap _
    simpa using (renameInProof Sum.inl h1).mul (renameInProof Sum.inr h2)
  · refine PolynomialCondition.mprInProof fun a ha => ?_
    have h1 : PolynomialCondition (Sum.elim (0 : G → ℕ) w ∘ Sum.inl) 0 (L a) := by
      rw [Sum.elim_comp_inl]
      exact finsuppWeightApplyMap _
    have h2 : PolynomialCondition (Sum.elim (0 : G → ℕ) w ∘ Sum.inr) κ (monomial a (1 : K)) := by
      rw [Sum.elim_comp_inr]
      exact monomialInProof_2 (hw a ha) _
    simpa using (renameInProof Sum.inl h1).mul (renameInProof Sum.inr h2)
  · intro A _ _ f y
    rw [eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, map_one,
      one_mul, ← comp_aeval_apply, ← hLe a]
    rfl
end lift

section level
variable {p : ℕ} [Fact p.Prime]

theorem wittVectorEqX_2 {S : Type} [CommRing S] {n : ℕ} (x : TruncatedWittVector p n S) :
    WittVector.truncate n x.out = x :=
  TruncatedWittVector.truncateFun_out x

theorem outEqCoeff {S : Type} [CommRing S] {m : ℕ} (x : TruncatedWittVector p (m + 1) S) :
    x.out.coeff 0 = x.coeff 0 := by
  simpa using TruncatedWittVector.coeff_out x 0

theorem wittVectorEqCoeff_37 {S : Type} [CommRing S] {m : ℕ} (x : WittVector p S) :
    (WittVector.truncate (m + 1) x).coeff 0 = x.coeff 0 := by
  rw [WittVector.coeff_truncate]
  rfl

variable (p) in
def depthInProof_2 (S : Type) [CommRing S] (m : ℕ) : TruncatedWittVector p (m + 1) S →+* S where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := S) (m + 1)), wittVectorEqCoeff_37, WittVector.one_coeff_zero]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_mul, wittVectorEqCoeff_37, wittVectorEqCoeff_37, wittVectorEqCoeff_37, WittVector.mul_coeff_zero]
  map_zero' := TruncatedWittVector.coeff_zero p (m + 1) S 0
  map_add' x y := by
    obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
    obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
    rw [← map_add, wittVectorEqCoeff_37, wittVectorEqCoeff_37, wittVectorEqCoeff_37, WittVector.add_coeff_zero]
end level

section frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Algebra Λ K] {s g ρ : ℕ}

variable (K) in
abbrev idealSpan_9 : 𝒜 →ₐ[Λ] K ⊗[Λ] 𝒜 := Algebra.TensorProduct.includeRight

theorem evalGtIdealSpan {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    eval₂ ((algebraMap K (K ⊗[Λ] 𝒜)).comp (algebraMap Λ K)) (fun i => idealSpan_9 (Λ := Λ) K (y i)) P = idealSpan_9 K (aeval y P) := by
  rw [comp_aeval_apply, aeval_def]
  congr 1

theorem aevalGtIdealSpan {ν : Type} (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    aeval (fun i => idealSpan_9 (Λ := Λ) K (y i)) (P.map (algebraMap Λ K)) = idealSpan_9 K (aeval y P) := by
  rw [aeval_def, eval₂_map, evalGtIdealSpan]

theorem idealSpanGt_3 (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {ν : Type}
    (y : ν → 𝒜) (P : MvPolynomial ν Λ) :
    evalIffAeval_2 p K (fun i => idealSpan_9 (Λ := Λ) K (y i)) (P.map σ) = idealSpan_9 K (aeval y P) := by
  rw [evalIffAeval_2, eval₂_map, ← evalGtIdealSpan]
  congr 1
  exact RingHom.ext fun c => by
    show algebraMap K (K ⊗[Λ] 𝒜) ((σ c).coeff 0) = algebraMap K (K ⊗[Λ] 𝒜) (algebraMap Λ K c)
    rw [hσ]

theorem elimGt_45 (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (β : B) :
    (fun o : Option (Fin s) => o.elim (idealSpan_9 (Λ := Λ) K (M.gen (M.fr (M.par β) (M.pos β))))
      fun i => idealSpan_9 (Λ := Λ) K (M.gen (M.fr β i))) =
      fun o => idealSpan_9 (Λ := Λ) K (M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β))) := by
  funext o
  cases o <;> rfl

def idealSpanGen_2 (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : TotalDegreeTopCondition K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, idealSpan_9 K (M.gen x) ∈ Φ.F 1) : RootParFinrankBoundJacData p K Φ g B where
  ξ β i := idealSpan_9 K (M.gen (M.fr β i))
  finiteIndexInProof β i := idealSpan_9 K (M.gen (M.fr' β i))
  inv β i := ⟨by rw [← map_mul, M.inv, map_one], hgen _, hgen _⟩
  root := M.root
  par := M.par
  rk := M.rk
  finrankBound_2 := M.finrankBound_2
  finiteDimensionalLePow := M.finiteDimensionalLePow
  pos := M.pos
  E β h :=
    { i₀ := M.pos β
      P := (M.P β).map σ
      u := idealSpan_9 K (M.gen (M.u β))
      u' := idealSpan_9 K (M.gen (M.u' β))
      deg := (mvPolynomialLeTotalDegree _ _).trans_lt (M.deg β)
      mem := ⟨hgen _, fun _ => hgen _, hgen _, hgen _⟩
      zero := by rw [elimGt_45, idealSpanGt_3 σ hσ, (M.rel β h).1, map_zero]
      hu := by rw [elimGt_45, pderiv_map, idealSpanGt_3 σ hσ, ← map_mul, (M.rel β h).2.1, map_one]
      hu' := by rw [elimGt_45, pderiv_map, idealSpanGt_3 σ hσ, ← map_mul, (M.rel β h).2.2, map_one] }
  step β h := ⟨(M.step β h).1, rfl, fun i hi => by simp only [(M.step β h).2 i hi]⟩
  jac β := idealSpan_9 K (M.jac β)
  genEqOne := by rw [M.genEqOne, map_one]
  genIdentity_5 β h := by
    have key : M.jac β = M.jac (M.par β) * -(M.gen (M.u β) *
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β))) := by
      linear_combination (-M.jac β) * (M.rel β h).2.2 +
        aeval (fun o : Option (Fin s) => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)))
          (pderiv (some (M.pos β)) (M.P β)) * M.genIdentity_5 β h
    show idealSpan_9 K (M.jac β) = idealSpan_9 K (M.jac (M.par β)) * -(idealSpan_9 K (M.gen (M.u β)) *
      evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim (idealSpan_9 K (M.gen (M.fr (M.par β) (M.pos β))))
        fun i => idealSpan_9 K (M.gen (M.fr β i))) (pderiv (some (M.pos β)) ((M.P β).map σ)))
    rw [elimGt_45, pderiv_map, idealSpanGt_3 σ hσ, key, map_mul, map_neg, map_mul]

theorem algHomIdentity_2 (S : Type) [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S]
    (φ : 𝒜 →ₐ[Λ] S) (a : 𝒜) : AlgHom.liftEquiv Λ K 𝒜 S φ (idealSpan_9 K a) = φ a := by
  show AlgHom.liftEquiv Λ K 𝒜 S φ ((1 : K) ⊗ₜ[Λ] a) = φ a
  rw [AlgHom.liftEquiv_tmul, one_smul]

def depthCommutes (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) (S : Type)
    [CommRing S] [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (m : ℕ)
    (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    𝒜 →ₐ[Λ] S :=
  { (depthInProof_2 p S m).comp χ with
    commutes' := fun c => by
      show depthInProof_2 p S m (χ (algebraMap Λ 𝒜 c)) = algebraMap Λ S c
      rw [hχ, IsScalarTower.algebraMap_apply Λ K S, hσ]
      exact (wittVectorEqCoeff_37 _).trans (WittVector.map_coeff _ _ _) }

def algHomLiftEquiv (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0)
    {H : ℕ} (Φ : TotalDegreeTopCondition K (K ⊗[Λ] 𝒜) s H) (hgen : ∀ x, idealSpan_9 K (M.gen x) ∈ Φ.F 1) (m : ℕ) (S : Type) [CommRing S]
    [Algebra K S] [Algebra Λ S] [IsScalarTower Λ K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
    (hχ : ∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) :
    (idealSpanGen_2 M σ hσ Φ hgen).Pt p K m S where
  f := AlgHom.liftEquiv Λ K 𝒜 S (depthCommutes σ hσ S m χ hχ)
  x β i := (χ (M.gen (M.fr β i))).out
  subMembership β i := by
    rw [outEqCoeff]
    exact (algHomIdentity_2 (K := K) S (depthCommutes σ hσ S m χ hχ) (M.gen (M.fr β i))).symm
  statement_eq_proof_type β hβ i hi j _ := by
    show (χ (M.gen (M.fr (M.par β) i))).out.coeff j = (χ (M.gen (M.fr β i))).out.coeff j
    rw [(M.step β hβ).2 i hi]
  rel β h j hj := by
    have h2 : (⇑(WittVector.truncate (m + 1)) ∘ fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out) =
        ⇑χ ∘ fun o => M.gen (o.elim (M.fr (M.par β) (M.pos β)) (M.fr β)) := by
      funext o
      cases o <;> exact wittVectorEqX_2 _
    have h1 : (WittVector.truncate (m + 1)).comp ((WittVectorDegrees.coeffEqSupport p K S).comp σ) = χ.comp (algebraMap Λ 𝒜) :=
      RingHom.ext fun c => (hχ c).symm
    have ht : WittVector.truncate (m + 1) (wittVector_22 p K (fun o : Option (Fin s) =>
        o.elim ((χ (M.gen (M.fr (M.par β) (M.pos β)))).out) fun i => (χ (M.gen (M.fr β i))).out)
        ((M.P β).map σ)) = 0 := by
      rw [wittVector_22, eval₂_map, eval₂_comp_left, h1, h2, ← eval₂_comp_left, ← aeval_def, (M.rel β h).1, map_zero]
    have := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at this
    exact this

theorem idealSpanGen (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K)
    (hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0) {H : ℕ} (Φ : TotalDegreeTopCondition K (K ⊗[Λ] 𝒜) s H)
    (hΦ : ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval fun x => idealSpan_9 K (M.gen x)).toLinearMap)
    (hgen : ∀ x, idealSpan_9 K (M.gen x) ∈ Φ.F 1) {l m D κ κ' : ℕ} (Q : idealMvPowerSeries K fun _ : Fin s => m + 1)
    (q : mvPolynomialWittVector_2 (K ⊗[Λ] 𝒜) s m) (β : B) {e : Fin s → ℤ} {ε N : ℕ}
    (hQ : ∀ (A : Type) [CommRing A] [Algebra K A] (z : (idealSpanGen_2 M σ hσ Φ hgen).Pt p K m A),
      ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev K _ (z.x (idealSpanGen_2 M σ hσ Φ hgen).root) Q =
        z.f ((idealSpanGen_2 M σ hσ Φ hgen).jac β * ∏ i, (idealSpanGen_2 M σ hσ Φ hgen).ξ β i) ^ (l * p ^ m) *
          eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) *
            z.f ((idealSpanGen_2 M σ hσ Φ hgen).finiteIndexInProof β v.1) ^ p ^ (v.2 + 1 : ℕ)) q)
    (hCF : SubalgebraEndMvPolynomialCondition p K (Φ.F D) κ q e ε N) (hκ : κ ≤ κ') : M.MvPolynomialElimCondition p K σ l m D κ' Q β e ε N := by
  obtain ⟨subalgebraEnd_3, houseCoeff, hIsWeightedHomogeneousGtOne, hSubalgebraEnd⟩ := hCF
  obtain ⟨R', hIdealSpanGen_2, hIdealSpanGen, hClear_2⟩ := aevalEqEval_21 (fun x => idealSpan_9 K (M.gen x)) D κ (smoothTransitionLog p) subalgebraEnd_3
    (fun a => hΦ D ▸ houseCoeff a) hIsWeightedHomogeneousGtOne
  refine ⟨R', hIdealSpanGen_2, hIdealSpanGen.mono hκ, ?_⟩
  intro S _ _ χ u u' t hχ hu ht hx
  letI : Algebra Λ S := ((algebraMap K S).comp (algebraMap Λ K)).toAlgebra
  haveI : IsScalarTower Λ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z := algHomLiftEquiv M σ hσ Φ hgen m S χ hχ
  have hf : ∀ a, z.f (idealSpan_9 K a) = (χ a).coeff 0 := fun a =>
    algHomIdentity_2 (K := K) S (depthCommutes σ hσ S m χ hχ) a
  have hinv : ∀ i, ((χ (M.gen (M.fr β i))).out).coeff 0 * z.f (idealSpan_9 K (M.gen (M.fr' β i))) = 1 := fun i => by
    rw [outEqCoeff, hf]
    show depthInProof_2 p S m (χ _) * depthInProof_2 p S m (χ _) = 1
    rw [← map_mul, ← map_mul, M.inv, map_one, map_one]
  have hxj : ∀ i, ∀ j ≤ m, ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat).coeff j =
      (u ^ (e i).toNat * u' i).coeff j := fun i j hj => by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩)
      (show WittVector.truncate (m + 1) ((χ (M.gen (M.fr β i))).out * u ^ (-e i).toNat) =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i) by rw [map_mul, map_pow, wittVectorEqX_2, hx i])
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
  have hchart := hSubalgebraEnd S z.f (fun i => (χ (M.gen (M.fr β i))).out) u' u
    (fun i => z.f (idealSpan_9 K (M.gen (M.fr' β i)))) t hinv hu ht hxj
  have hGenIdentity : z.f ((idealSpanGen_2 M σ hσ Φ hgen).jac β * ∏ i, (idealSpanGen_2 M σ hσ Φ hgen).ξ β i) = (χ (M.existsMatrixTrace β)).coeff 0 := by
    rw [← hf]
    show z.f (idealSpan_9 K (M.jac β) * ∏ i, idealSpan_9 K (M.gen (M.fr β i))) = z.f (idealSpan_9 K (M.jac β * ∏ i, M.gen (M.fr β i)))
    rw [map_mul (idealSpan_9 K), map_prod]
  have hzQ : ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      (χ (M.existsMatrixTrace β)).coeff 0 ^ (l * p ^ m) * eval₂ z.f.toRingHom (fun v => ((χ (M.gen (M.fr β v.1))).out).coeff (v.2 + 1) *
        z.f (idealSpan_9 K (M.gen (M.fr' β v.1))) ^ p ^ (v.2 + 1 : ℕ)) q := by
    rw [← hGenIdentity]
    exact hQ S z
  have hG : (fun a => (χ (M.gen a)).coeff 0) = fun a => z.f (idealSpan_9 K (M.gen a)) := funext fun a => (hf _).symm
  rw [hzQ, hG, hClear_2 S z.f (elimCoeff p u u' t), ← hchart]
  ring

end frames

theorem _root_.Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_11 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], CardConditionCondition_11 p K := by
  intro p _ K _ _ naturalInProof_51 leOfDvd_2 hNeZeroMeasurableCondition hcInProof_6 hcInProof_5 Λ 𝒜 G B _ _ _ _ _ s g ρ l c' M σ hs hl hc'
  letI : Algebra Λ K := ((WittVector.constantCoeff (p := p) (R := K)).comp σ).toAlgebra
  have hσ : ∀ c, algebraMap Λ K c = (σ c).coeff 0 := fun _ => rfl
  have hg : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) (M.deg M.root)
  obtain ⟨Φ, hΦ⟩ := hcInProof_5 s g ρ (K ⊗[Λ] 𝒜) G (fun i => idealSpan_9 K (M.gen (M.fr M.root i))) (fun x => idealSpan_9 K (M.gen x))
    (M.δ.map (algebraMap Λ K)) (fun a => idealSpan_9 K (M.ω a)) (by rw [M.hOneIdentity_2, map_one])
    (by rw [aevalGtIdealSpan]; exact M.hIsUnitLeG.1.map _)
    ((mvPolynomialLeTotalDegree _ _).trans M.hIsUnitLeG.2) hg (fun x a => by
      obtain ⟨μ, hμ, heq⟩ := M.table x a
      refine ⟨fun b => (μ b).map (algebraMap Λ K),
        fun b => (mvPolynomialLeTotalDegree _ _).trans (hμ b), ?_⟩
      simp only [aevalGtIdealSpan]
      rw [← map_mul, ← map_mul, heq, map_sum]
      simp only [map_mul])
  have hgen : ∀ x, idealSpan_9 K (M.gen x) ∈ Φ.F 1 := fun x => by
    rw [hΦ]
    exact ⟨X x, (mem_restrictTotalDegree _ _ _).2 (by rw [totalDegree_X]), by simp⟩
  obtain ⟨Q, q, hAevalGtElim, hDegreeEqWithBot, hq, logHeightLeFinrank⟩ := naturalInProof_51 s g ((ρ + 1) * g ^ s) l c' B (K ⊗[Λ] 𝒜) Φ (idealSpanGen_2 M σ hσ Φ hgen) hs hg
    (by positivity) hl hc'
  refine ⟨Q, hAevalGtElim, hDegreeEqWithBot, fun β => ?_⟩
  obtain ⟨hqc, hqW, coeffCondition_101⟩ := hq β
  have hMvPolynomialIdentity_3 := fun (A : Type) [CommRing A] [Algebra K A] (z : (idealSpanGen_2 M σ hσ Φ hgen).Pt p K (2 ^ l) A) => logHeightLeFinrank A z β
  refine ⟨idealSpanGen M σ hσ Φ hΦ hgen Q (q β) β hMvPolynomialIdentity_3 (leOfDvd_2 _ s _ _ _ (q β) hqc hqW) ?_,
    fun e he => ?_, fun e => idealSpanGen M σ hσ Φ hΦ hgen Q (q β) β hMvPolynomialIdentity_3
      (hcInProof_6 _ s _ _ _ (q β) hqc hqW e) ?_⟩
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]
  · obtain ⟨i₀, hi₀⟩ := he
    have h := hNeZeroMeasurableCondition _ s _ _ _ (q β) hqc hqW e i₀ _ hi₀ (coeffCondition_101 e i₀)
    have hminImpl : ∀ a b c : ℕ, min (a * c) (b * c) = min a b * c := fun a b c => by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, min_eq_left (Nat.mul_le_mul_right c hab)]
      · rw [min_eq_right hab, min_eq_right (Nat.mul_le_mul_right c hab)]
    rw [hminImpl] at h
    exact idealSpanGen M σ hσ Φ hΦ hgen Q (q β) β hMvPolynomialIdentity_3 h (le_of_eq (by ring))
  · nlinarith [Nat.zero_le ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)]

end Arithmetic.WittVectorMethod.BlowupSubstitution.TruncateFunOutCoeffOutTheory
