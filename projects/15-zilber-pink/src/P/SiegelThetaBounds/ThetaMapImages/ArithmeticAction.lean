import P.SiegelThetaBounds.ThetaMapImages.Chart2
import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.TowEqFalseIffTheory
open MvPolynomial PureShimura.H.SubringClassBasTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt SiegelModularVarieties.IntegralClosureBounds
open PureShimura.N (intermediateFieldInProof subalgebraInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem subalgebraCondition (s) : up T E s ∈ subringInProof_15 T := by
  rcases s with s | s
  exacts [pow_mem (subringMembership_6 T _) E, subringMembership_6 T _]
theorem mvPolynomialIffEven (subalgebraInProof_4 : 0 < E) (s) : T s ∈ subringInProof_15 (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ aMemSubring_2 subalgebraInProof_4 (subringMembership_6 (up T E) (.inl 0)), subringMembership_6 (up T E) (.inr s)]
theorem subringMembership_29 (subalgebraInProof_4 : 0 < E) (g : L ≃ₐ[submoduleMatrix_5 (up T E)] L) (a : L) (h : a ∈ subringInProof_15 T) : g a ∈ subringInProof_15 T :=
  subringMembership_12 (.id L) subalgebraCondition (subringMembership_9 (g : L →+* L) (commutesSubgroupEquivEq g) (subringMembership_12 (.id L) (mvPolynomialIffEven subalgebraInProof_4) h))
theorem isTranscendenceBasisInProof_11 (subalgebraInProof_4 : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := isTranscendenceBasisInProof hT fun s => aMembership_6 (mvPolynomialIffEven subalgebraInProof_4 s)
theorem cjImpl (subalgebraInProof_4 : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : subringInProof_15 T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[submoduleMatrix_5 (up T E)] L, ∀ b ∈ subringInProof_15 T, s (val φ b) = val φ (g b) := by
  have := (isTranscendenceBasisInProof_11 subalgebraInProof_4 hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := PureShimura.N.matrixZModIdentity_16 (subringMembership_29 subalgebraInProof_4) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (subfieldClosureSubfield (isTranscendenceBasisInProof_11 subalgebraInProof_4 hT).1).algebraMapIdentity_33 (b := k) (e ▸ subringIffIsIntegralElem.1 (subringMembership_12 (.id L) (mvPolynomialIffEven subalgebraInProof_4) b.2))
    rw [← evalIdentity_13 φ, ← evalIdentity_13 (s.comp φ), ← e, ← hf]
    exact (mvPolynomialIdentity_3 φ subalgebraCondition f).trans (.trans (by simp only [unfoldIsUnitEq, h]) (mvPolynomialIdentity_3 _ subalgebraCondition f).symm)
  exact ⟨g, fun b hb => by rw [valInProof φ hb, valInProof φ (subringMembership_29 subalgebraInProof_4 g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure mvPolynomialInProof_2 (Λ : Ls C ζ m l Y) (c₀ : Fin (C.r 3)) (p : MatrixMvPolynomialCondition D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : MvPolynomialAevalCondition_10
  hz : IsIntegralSubgroupCondition C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : DepCondition Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = elimMvPolynomial C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  jV : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ subringInProof_15 T
variable {Λ : Ls C ζ m l Y} {c₀ : Fin (C.r 3)} {p : MatrixMvPolynomialCondition D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : mvPolynomialInProof_2 Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem mvPolynomialInProof_2.arithmeticActionImpl (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.mapDomainEqDegree g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => valInProof _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.jV x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.jV _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem mvPolynomialInProof_2.subringMembership_90 (r) : i (t r) ∈ subringInProof_15 T := S.mon r ▸ mul_mem (pow_mem (subringMembership_6 T _) _) (subringMembership_6 T _)
theorem mvPolynomialInProof_2.mulMemSubring {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ subringInProof_15 T := by simpa using subringMembership_12 i S.subringMembership_90 (S.tow.2.2.1 ψ h)
theorem mvPolynomialInProof_2.monPowMulEq (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem mvPolynomialInProof_2.towResolveRightMem (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ subringInProof_15 T, ∀ y ∈ subringInProof_15 T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using subringMembership_12 (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.subringMembership_90 r) (S.tow.2.2.1 ψ b)) (S.mulMemSubring b)) _
    (subringMembership_12 i S.subringMembership_90 d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem mvPolynomialInProof_2.existsMvPolynomialTotalDegree (algebraicIndependent : PureShimura.N.ValueGroupValuationSubringCondition) (hψ : ∀ O, intermediateFieldInProof (mvPolynomialInProof_8 T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, totalDegreeEqAeval (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : ValuationSubringIdealCondition T W (ν * V x) := fun O polynomialMvPolynomial => by
  classical
  obtain ⟨π, hπ, o⟩ := polynomialMvPolynomial.1
  have spanInProof_21 : ∀ b ∈ subringInProof_15 T, b ∈ O := fun b h => (isIntegralIffPolynomial _).1 (subringIffIsIntegralElem.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (spanInProof_21 b h)
  refine ⟨spanInProof_21 _ (S.jV x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (subringMembership_6 T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, k1Impl, k2Impl, -, k4⟩ := algebraicIndependent _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.elimInProof hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (commutesSubgroupEquivEq g) fun b h => hg b (subringIffIsIntegralElem.1 h)
    obtain ⟨γ, hγ⟩ := S.arithmeticActionImpl (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.monPowMulEq κ (Sum.forall.2 ⟨fun _ => k1Impl, fun _ => k2Impl _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.mapDomainEqDegree (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (k4 _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (polynomialMvPolynomial.2 _ (subringIffIsIntegralElem.1 (natCast_mem _ _)) l).ne un
  have iccSelf := isUnitInProof_7 (a := N) ⟨M * ν * NF, by ring⟩ u1
  have aevalIdentity_140 : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O polynomialMvPolynomial ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.arithmeticActionImpl g (S.towResolveRightMem g (fun r => by rw [S.mon]; simp [commutesSubgroupEquivEq]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact PureShimura.N.mulStrictBound (le y b) c) (fun ψ b => hg _ (subringIffIsIntegralElem.1 (S.mulMemSubring b)))
    fun ψ b => by simp [iccSelf, aevalIdentity_140 ψ b])
  obtain ⟨O', hO⟩ := mvPolynomialEqAdjoin (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have mvPolynomialEqDet : ∀ c, totalDegreeEqAeval (C.θ 3) c₀ p c ≠ 0 → O'.valuation (totalDegreeEqAeval (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← aevalIdentity_140 ψ b, ← z, map_mul, isUnitInProof_7 (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, q1Impl, q2Impl⟩ := (powIdentity_2 C).model.aevalIdentity_3 p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (isUnitInProof_7 (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, q1Impl, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (totalDegreeEqAeval (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (mvPolynomialEqDet c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => mvPolynomialEqDet c (div_ne_zero (Finset.prod_ne_zero_iff.1 q2Impl c h) S.p0)
  have := hg _ (subringIffIsIntegralElem.1 (S.jV (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, isUnitInProof_7 (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.jV _).1, ← (S.jV _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def mvPolynomialInProof_2.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[submoduleMatrix_5 (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ subringInProof_15 T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.mapDomainEqDegree z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (subringMembership_29 S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (subringMembership_29 S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [Ls.mapDomainEqDegree] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem mvPolynomialInProof_2.inlEqOne (g : L ≃ₐ[submoduleMatrix_5 (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (commutesSubgroupEquivEq g (.inl 0))
theorem mvPolynomialInProof_2.existsEquivPerm (pu : ForAllDataValuationSubringCondition) (hT : ∀ s, T s ∈ W) (un : ∀ x, ValuationSubringIdealCondition T W (ν * V x)) (subInProof_14 : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvPolynomialInProof_8 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have rtImpl : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := SiegelModularVarieties.hPowIdentity_8.oneIdentity_27 W.valuation S.e0.ne' b
    have tendstoGtAtTop := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq tendstoGtAtTop).1 (SiegelModularVarieties.hPowIdentity_8.oneIdentity_17 W.valuation subInProof_14 (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one tendstoGtAtTop, map_div₀, r1, div_one]))
  have finrankEqSubmodule : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := rtImpl (by rw [← map_pow, S.inlEqOne, map_one]) (S.inlEqOne z.1) (hz.1 _ (aMemSubring_2 S.e0 (S.inlEqOne z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := SiegelModularVarieties.GaloisOrbitLemmas.PbImpl.algebraicNumbersIdentity_3 S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((finrankEqSubmodule y hy k).trans (.trans (congrArg (· * _) (rtImpl
      (by rw [pow_right_comm, S.inlEqOne, one_pow]) (by rw [pow_right_comm, S.inlEqOne, one_pow]) h)) (finrankEqSubmodule z hz s).symm)), fun r =>
      commutesSubgroupEquivEq (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => aevalElimInr Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.jV _).1, ← (S.jV _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, q1Impl, q2Impl, q3Impl⟩ := top _ _ ne
  refine q3Impl (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (subringIffIsIntegralElem.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (mvPolynomialInProof_8 T)) ?_) q1Impl) q2Impl)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end PureShimura.H.TowEqFalseIffTheory
