import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.MinpolyIdentityPrimeDvdPrimeIffEqGt
import P.EffectiveAbelianVarieties.RiemannForms.MatrixFromCols
import P.EffectiveAbelianVarieties.RiemannForms.FlatLeCard

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero

theorem xEqZero_11 {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G} (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem pIdentity_39 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q, n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) : f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, hvImpl⟩ := JzImpl.rangeEqPow_9 (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := hvImpl S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero, neg_zero]

theorem powEqZ (γ : RingAut AlgebraicNumbers) (Z : Finset AlgebraicNumbers) : ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : AlgebraicNumbers => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite AlgebraicNumbers)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : snocLast} [NumberField K] [NumberField L] [NumberField M] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}
  {g p : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ MatrixMvPolynomialMatrixZeroLocus A} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p}

omit [NumberField K] in
theorem pIdentity_10 {γ : DualCondition K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P := (ChartsAndUniformization.finInf K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (xEqZero_11 ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem finrankBound_64 {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : subfieldInProof_2 (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : DualCondition L, KInProof ε π φ (AlgebraicNumberSetting.finrankBound le γ)) : ∃ Y : Ab L e ε (Fin n), ∀ γ : DualCondition L,
      ((∀ (j : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), 2 ^ j • P = 0 → AlgebraicNumberSetting.finrankBound le γ • P = P) → ∀ j, quotientAddGroupMkSurjective Y.Φ γ (2 ^ j)) ∧
        ∀ a : ZmultiplesCarrier (Fin n), ∃ a' : ZmultiplesCarrier (Fin n), Y.Φ γ a = a' ∧ ∀ i, AlgebraicNumberSetting.finrankBound le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, minpolyIdentity, law⟩ := z.castGtNeSec
  let w : DualCondition L →* AddMonoid.End (AllData.MatrixMvPolynomialMatrixZeroLocus A) :=
    (DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le)
  let ρ : ι → ZmultiplesCarrier (Fin n) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, -, u⟩ := law _ (f γ) N inlInr_2
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ ChartsAndUniformization.submoduleInProof_19 (Fin n) := z.low
  have up : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 (Fin n), ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd w ρ (ChartsAndUniformization.submoduleInProof_19 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, natDegreeBound⟩ := ComplexTori.T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := 2) l z.iso.ne
  have fx : ∀ γ : DualCondition L, (∀ (j : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A), 2 ^ j • P = 0 → AlgebraicNumberSetting.finrankBound le γ • P = P) →
      ∀ j, quotientAddGroupMkSurjective Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_14 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := natDegreeBound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have avImpl : AlgebraicNumbersAddMonoidEndData ε θ Φ := by
    refine leftNeZeroOfMulInjective minpolyIdentity ⟨fun γ N inlInr_2 => ?_, fun N inlInr_2 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N inlInr_2
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : toLexInProof (Fin n) N × ι => ThetaConstants.subgroupRingAut.pIdentity_18 (ρ x.2 (natDegreeEqEval x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := ChartsAndUniformization.NatCastPosMemZmultiplesIffTheory.subMembership_4 inlInr_2 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AlgebraicNumberSetting.finrankBound le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.factorialBoundIdentity.existsMvPolynomialTotalDegree.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, avImpl, minpolyIdentity⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem pIdentity_31 (b : KerIsOfFinAddOrderRangeKerData A X π) (t : p ≠ 2)
    (h : ∀ γ : DualCondition K, SubalgebraMatrixCondition ι 1 γ.1 → ∀ (j : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), 2 ^ j • P = 0 → γ • P = P) {γ : DualCondition K}
    (f : SubalgebraMatrixCondition ι 1 γ.1) : ∀ (N : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), ¬ p ∣ N → N • P = 0 → γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ := aevalAevalEqEvalEval (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have honeImpl : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.minpolyIdentity.ex, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, hSpecMapEqCover_2⟩ := zIdentity_5 (K := K) (by norm_num) honeImpl
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A (by norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, hSpecMapEqCover⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le₁)) fin le_rfl
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  obtain ⟨Y, hY⟩ := finrankBound_64 z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(hSpecMapEqCover (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : RankMatrixCondition (PadicAlgClNormedFieldTheory.isPrimeIffEval (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := hSpecMapEqCover_2 γ (AlgebraicNumbersCondition.zIdentity_15 E (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d))))) f honeImpl)
  have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : DualCondition K₂) (i : SubalgebraMatrixCondition ι 1 τ.1) := (hY τ).1 (h (AlgebraicNumberSetting.finrankBound (le₁.trans le₂) τ) i)
  refine pIdentity_10 z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ := b.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.gEqInl fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (primQuotientAddGroup Y t (by decide) dvd_rfl
    (minpolyIdentityPrimeDvdPrimeIffEqGt Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem iffPrimeOut (b : KerIsOfFinAddOrderRangeKerData A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hRDivisibility : 8 ∣ r) :
    (∀ γ : DualCondition K, SubalgebraMatrixCondition ι 1 γ.1 → ∀ (N : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), ¬ p ∣ N → N • P = 0 → γ • P = P) ↔
      (∀ γ : DualCondition K, SubalgebraMatrixCondition ι 1 γ.1 → ∀ P : MatrixMvPolynomialMatrixZeroLocus A, 4 • P = 0 → γ • P = P) ∧
        ThetaConstants.K.TwoFamGenSymData ι fun c : toLexInProof (Fin g) r => X.θ (natDegreeEqEval c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j := fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2), minpolyIdentityPrimeDvdPrimeIffEqGt X t r₀ hRDivisibility fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => pIdentity_31 b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_11 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.overSpec τ (AlgebraicNumberSetting.finrankBound b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (AlgebraicNumberSetting.finrankBound b.le τ) f (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.avImpl.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := powEqZ γ.1 (S ∪ Finset.univ.image fun i => (β i : AlgebraicNumbers))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z := fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : SubalgebraMatrixCondition ι 1 (γ ^ k).1 := by simpa only [one_pow] using succInProof_4 f k
  refine pIdentity_39 (fun n z => (ChartsAndUniformization.finInf K A n z).1) (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
  rw [← map_pow]
  refine pIdentity_10 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ := b.gEqInl (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1 ((b.overSpec ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (primQuotientAddGroup X t r₀ hRDivisibility u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end ExplicitAbelianVarieties
