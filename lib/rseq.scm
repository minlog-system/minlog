;; 2024-01-07.  rseq.scm.  Based on librseq16.scm leaving out theorems
;; for reordering finite sums, and NatSum NatProd Gauss tricks

;; (load "~/git/minlog/init.scm")

;; (set! COMMENT-FLAG #f)
;; (libload "nat.scm")
;; (libload "list.scm")
;; (libload "pos.scm")
;; (libload "int.scm")
;; (libload "rat.scm")
;; (libload "rea.scm")
;; (set! COMMENT-FLAG #t)

(if (not (assoc "nat" ALGEBRAS))
    (myerror "First execute (libload \"nat.scm\")")
    (if (not (assoc "pos" ALGEBRAS))
	(myerror "First execute (libload \"pos.scm\")")
	(if (not (assoc "int" ALGEBRAS))
	    (myerror "First execute (libload \"int.scm\")")
	    (if (not (assoc "rat" ALGEBRAS))
		(myerror "First execute (libload \"rat.scm\")")
		(if (not (assoc "rea" ALGEBRAS))
		    (myerror "First execute (libload \"rea.scm\")"))))))

(display "loading rseq.scm ...") (newline)

;; 1.  Completeness and convergence
;; ================================

;; Theorems in 1.  Completeness and convergence
;; RCauchyElim
;; RealCauchyToReals
;; RealCauchyToMon
;; RealCauchyToRCauchy
;; RealCompleteAux1
;; RealCompleteAux2
;; RLim
;; RLimExFree
;; RealLimReal
;; RealCompleteAux3 (was RealCauchyConvMod)
;; RealComplete
;; RConvLimElim
;; RealConvLimElim1 (appears in src/pproof.scm)
;; RealConvLimElim2 (appears in src/pproof.scm)
;; RealConvLimToMon
;; RealConvLimToRConvLim
;; RealCompleteCor all xs,M(RealCauchy xs M -> RealConvLim xs(cRLim xs M)M)
;; RealConvLimLe
;; RealConvLimEq
;; RCauchyCompat
;; MonCompat
;; RealConvLimUniq
;; RealLimConst
;; RConvLimCompat, RealConvLimCompat
;; RConvLimMonLe, RealConvLimMonLe
;; RealConvLimPlusConstR, RealConvLimPlusConstL
;; RealConvLimPlus
;; RealConvLimUMinus
;; RealConvLimTimesConstR, RealConvLimTimesConstL
;; RConvLimTimes, RealConvLimTimes
;; RConvLimTimesSym, RealConvLimTimesSym
;; RealCauchyCompat
;; RCauchyMon, RealCauchyMon
;; RCauchyAbs, RealCauchyAbs
;; RConvLimToRCauchy, RealConvLimToCauchy
;; RCauchyBdTimes, RealCauchyBdTimes
;; RCauchyPlusConvZero, RealCauchyPlusConvZero
;; GeomSeqRealConvLimAux
;; GeomSeqRealConvLim

;; We define the predicates (RCauchy xs M), (RealCauchy xs M) and
;; (RealConvLim xs x M).  Then we define the constant (RealLim xs M).
;; Since (RealLim xs M) is not normal, we provide (cRLim xs M) as an
;; equivalent alternative (provided RLim is animated).  Then we prove
;; RealComplete: RealCauchy xs M -> RealConvLim xs(RealLim xs M)M.
;; This says that every modulated Cauchy sequence of reals converges
;; with the same modulus to its limit.

(add-var-name "xs" "ys" (py "nat=>rea"))

(add-ids
 (list (list "RCauchy" (make-arity (py "nat=>rea") (py "pos=>nat"))))
 '("all xs,M(
    all p,n,m(M p<=n -> M p<=m -> abs(xs n+ ~(xs m))<<=(1#2**p)) ->
    RCauchy xs M)" "RCauchyIntro"))

;; RCauchyElim
(set-goal "all xs,M(RCauchy xs M ->
    all p,n,m(M p<=n -> M p<=m -> abs(xs n+ ~(xs m))<<=(1#2**p)))")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RCauchyElim")

;; We will also need RealCauchy

(add-ids
 (list (list "RealCauchy" (make-arity (py "nat=>rea") (py "pos=>nat"))))
 '("all xs,M(
   all n Real(xs n) -> Mon M -> RCauchy xs M -> RealCauchy xs M)"
   "RealCauchyIntro"))

;; RealCauchyToReals
(set-goal "all xs,M(RealCauchy xs M -> all n Real(xs n))")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealCauchyToReals")

;; RealCauchyToMon
(set-goal "all xs,M(RealCauchy xs M -> Mon M)")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealCauchyToMon")

;; RealCauchyToRCauchy
(set-goal "all xs,M(RealCauchy xs M -> RCauchy xs M)")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealCauchyToRCauchy")

;; The real numbers were built by completion of the rationals viewed as
;; metric space.  We show that a further completion (this time of the
;; reals) does not yield anything new, i.e., that every Cauchy sequence
;; xs of reals with modulus M converges (even with the same modulus) to
;; an already existing real, defined as RealLim xs M.  This is the
;; content of the theorem RealComplete below.

;; The first part uses work of Max Zeuner (semws18/completeness.scm) and
;; Wolfgang Boehnisch (semws19/completeness.scm).  The second part is
;; based on Jan Belle's Master Thesis (2021).

;; To define RealLim we need to diagonalize.

(add-var-name "ass" (py "nat=>nat=>rat"))
(add-var-name "Ns" (py "nat=>pos=>nat"))

;; In RealSeqApprox we use cNatPos for the following reason.  Unfolding
;; NatToPos n is complex: because of the binary structure of pos GRec
;; is used.  Hence we use cNatPos instead (with NatPos deanimated) and
;; NatPosExFree : all n cNatPos n=NatToPos n

;; RealCompleteAux1
(set-goal "all ass,Ns,xs,bs(
 all n xs n eqd RealConstr(ass n)(Ns n) ->
 all n Real(xs n) ->
 all n bs n=ass n(Ns n(cNatPos n)) ->
 all n abs(bs n+ ~(xs n))<<=(1#2**n))")
(assume "ass" "Ns" "xs" "bs" "xsDef" "Rxs" "bsDef" "n")
(use "RealLeTrans" (pt "RealConstr([n0](1#2**cNatPos n))([p]Zero)"))
;; 3,4
(simp "xsDef")
(simp "bsDef")
(use "RatCauchyConvMod")
(simp "<-" "xsDef")
(use "Rxs")
(use "Truth")
;; ?^4:(1#2**cNatPos n)<<=(1#2**n)
(use "RatLeToRealLe")
(simp "RatLe0CompRule")
(simp "IntTimes2RewRule")
(simp "IntTimes2RewRule")
(simp "IntLe4CompRule")
(use "PosLeMonPosExp")
(simp "NatPosExFree")
(cases (pt "n"))
(assume "Useless")
(use "Truth")
(assume "n0" "Useless")
(simp "PosToNatToPosId")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealCompleteAux1")

;; RealCompleteAux2
(set-goal "all ass,Ns,xs,M,bs,K(
 all n Real(xs n) ->
 all p,n,m(M p<=n -> M p<=m -> abs(xs n+ ~(xs m))<<=(1#2**p)) ->
 all n xs n eqd RealConstr(ass n)(Ns n) ->
 all n bs n=ass n(Ns n(cNatPos n)) ->
 all p K p=M(PosS p)max PosS(PosS p) ->
 all p,n,m(K p<=n -> K p<=m -> abs(bs n+ ~(bs m))<<=(1#2**p)))")
(assume "ass" "Ns" "xs" "M" "bs" "K" "Rxs" "xsCs" "xsDef" "bsDef" "KDef"
	"p" "n" "m" "nBd" "mBd")
;; Split (1#2**p)
(use "RealLeTrans" (pt "RealPlus(1#2**n)(1#2**PosS p)+(1#2**m)"))
;; 3,4
;; ?^3:abs(bs n+ ~(bs m))<<=RealPlus(1#2**n)(1#2**PosS p)+(1#2**m)
;; First replace ~,+,abs on rat by their counterparts on rea
(use "RealLeTrans" (pt "abs(bs n+RealUMinus(bs m))"))
;; 5,6
(simpreal "<-" "RatUMinusRealUMinus")
(simpreal "<-" "RatPlusRealPlus")
(simpreal "<-" "RatAbsRealAbs")
(use "RealLeRefl")
(autoreal)
;; 6
(simpreal
 (pf "bs n+RealUMinus(bs m)===bs n+ ~(xs n)+(xs n+ RealUMinus(bs m))"))
;; This will be proved by RealPlusInsert
(use "RealLeTrans" (pt "abs(bs n+ ~(xs n))+abs(xs n+ RealUMinus(bs m))"))
(use "RealLeAbsPlus")
(autoreal)
(simpreal "<-" "RealPlusAssoc")
(use "RealLeMonPlusTwo")
;; 21,22
;; ?^22:abs(xs n+ ~(bs m))<<=RealPlus(1#2**PosS p)(1#2**m)
;; ?^21:abs(bs n+ ~(xs n))<<=(1#2**n)
(use "RealCompleteAux1" (pt "ass") (pt "Ns"))
(use "xsDef")
(use "Rxs")
(use "bsDef")
;; 22
;; Here with RealUMinus
(simpreal
 (pf "xs n+RealUMinus(bs m)===xs n+ ~(xs m)+(xs m+ RealUMinus(bs m))"))
;; 26,27
;; 26 will be proved by RealPlusInsert
(use "RealLeTrans" (pt "abs(xs n+ ~(xs m))+abs(xs m+ RealUMinus(bs m))"))
(use "RealLeAbsPlus")
(autoreal)
(use "RealLeMonPlusTwo")
(use "xsCs")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB1")
(use "nBd")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB1")
(use "mBd")
;; ?^39:abs(xs m+ ~(bs m))<<=(1#2**m)
(simpreal "RealPlusComm")
(simpreal "<-" "RealAbsUMinus")
(simpreal "RealUMinusPlus")
(simpreal "RealUMinusUMinus")
;; ?^50:abs(bs m+ ~(xs m))<<=(1#2**m)
(use "RealCompleteAux1" (pt "ass") (pt "Ns"))
(use "xsDef")
(use "Rxs")
(use "bsDef")
(autoreal)
;; ?^27:xs n+ ~(bs m)===xs n+ ~(xs m)+(xs m+ ~(bs m))
(use "RealPlusInsert")
(autoreal)
;; ?^12:bs n+ ~(bs m)===bs n+ ~(xs n)+(xs n+ ~(bs m))
(use "RealPlusInsert")
(autoreal)
;; ?^4:RealPlus(1#2**n)(1#2**PosS p)+(1#2**m)<<=(1#2**p)
(simpreal "<-" "RatPlusRealPlus")
(simpreal "<-" "RatPlusRealPlus")
(use "RatLeToRealLe")
(use "RatLeTrans" (pt "(1#2**PosS(PosS p))+(1#2**PosS p)+(1#2**PosS(PosS p))"))
(use "RatLeMonPlus")
(use "RatLeMonPlus")
(ng #t)
(use "PosLeMonPosExp")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB2")
(use "nBd")
(use "Truth")
(ng #t)
(use "PosLeMonPosExp")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB2")
(use "mBd")
;; ?^65:(1#2**PosS(PosS p))+(1#2**PosS p)+(1#2**PosS(PosS p))<=(1#2**p)
(simp
 (pf "(1#2**PosS(PosS p))+(1#2**PosS p)=(1#2**PosS p)+(1#2**PosS(PosS p))"))
(simp "<-" "RatPlusAssoc")
(simprat "RatPlusHalfExpPosS")
(simprat "RatPlusHalfExpPosS")
(use "RatLeRefl")
(use "Truth")
(use "RatPlusComm")
;; Proof finished.
;; (cp)
(save "RealCompleteAux2")

(add-program-constant "RealLim" (py "(nat=>rea)=>(pos=>nat)=>rea"))

(add-computation-rules
 "RealLim xs M"
 "RealConstr([n](xs n)seq((xs n)mod(cNatPos n)))
            ([p]M(PosS p)max PosS(PosS p))")

;; RealLimTotal
(set-totality-goal "RealLim")
(assume "xs^" "Txs" "M^" "TM")
(ng)
(intro 0)
(fold-alltotal)
(assume "n")
(use "RealSeqTotal")
(use "Txs")
(use "NatTotalVar")
(use "RealModTotal")
(use "Txs")
(use "NatTotalVar")
(use "PosTotalVar")
;; 5
(fold-alltotal)
(assume "p")
(use "NatMaxTotal")
(use "TM")
(use "PosTotalVar")
(use "NatTotalVar")
;; Proof finished.
;; (cdp)
(save-totality)

;; RLim
(set-goal "all xs,M exl x x eqd RealLim xs M")
(assume "xs" "M")
(intro 0 (pt "RealLim xs M"))
(intro 0)
;; Proof finished.
;; (cp)
(save "RLim")

(animate "RLim")

;; RLimExFree
(set-goal "all xs,M cRLim xs M eqd RealLim xs M")
(assume "xs" "M")
(ng #t)
(intro 0)
;; Proof finished.
;; (cp)
(save "RLimExFree")

(deanimate "RLim")

(set-totality-goal "cRLim")
(fold-alltotal)
(assume "xs")
(fold-alltotal)
(assume "M")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use the deanimated cRLim instead of RealLim.

;; RealLimReal
(set-goal "all xs,M(RealCauchy xs M -> Real(cRLim xs M))")
(assume "xs" "M" "RC")

(assert "all n Real(xs n)")
(use "RealCauchyToReals" (pt "M"))
(use "RC")
;; Assertion proved.
(assume "Rxs")

(assert "Mon M")
(use "RealCauchyToMon" (pt "xs"))
(use "RC")
;; Assertion proved.
(assume "MonM")

(assert "RCauchy xs M")
(use "RealCauchyToRCauchy")
(use "RC")
;; Assertion proved.
(assume "RCxsM")

(simp "RLimExFree")
(intro 0)
;; 16,17
(intro 0)
(assume "p" "n" "m" "nBd" "mBd")
(use "RealLeToRatLe")
(ng #t)

;; To apply RealCompleteAux2 we need assDef NsDef xsChar bsDef KDef
;; Introduce assDef
(assert "exl ass all n ass n eqd(xs n)seq")
(intro 0 (pt "[n](xs n)seq"))
(assume "n1")
(use "InitEqD")
(assume "assEx")
(by-assume "assEx" "ass" "assDef")

;; Introduce NsDef
(assert "exl Ns all n Ns n eqd(xs n)mod")
(intro 0 (pt "[n](xs n)mod"))
(assume "n1")
(use "InitEqD")
(assume "NsEx")
(by-assume "NsEx" "Ns" "NsDef")

;; Introduce xsChar
(assert "all n xs n eqd RealConstr(ass n)(Ns n)")
(assume "n1")
(simp "assDef")
(simp "NsDef")
(cases (pt "xs n1"))
(ng #t)
(assume "as" "M1" "Useless")
(use "InitEqD")
(assume "xsChar")

;; Introduce bsDef
(assert "exl bs all n bs n =ass n(Ns n(cNatPos n))")
(intro 0 (pt "[n]ass n(Ns n(cNatPos n))"))
(assume "n1")
(use "Truth")
(assume "bsEx")
(by-assume "bsEx" "bs" "bsDef")

;; Introduce KDef
(assert "exl K all p K p=M(PosS p)max PosS(PosS p)")
(intro 0 (pt "[p]M(PosS p)max PosS(PosS p)"))
(assume "p1")
(use "Truth")
(assume "KEx")
(by-assume "KEx" "K" "KDef")

(simp "<-" "assDef")
(simp "<-" "NsDef")
(simp "<-" "bsDef")
(simp "<-" "assDef")
(simp "<-" "NsDef")
(simp "<-" "bsDef")
(use "RealCompleteAux2" (pt "ass") (pt "Ns") (pt "xs") (pt "M") (pt "K"))
(use "Rxs")
(use "RCauchyElim")
(use "RCxsM")
(use "xsChar")
(use "bsDef")
(use "KDef")
;; ?^64:K p<=n
(simp "KDef")
(use "NatLeTrans" (pt "(RealLim xs M)mod p"))
(ng #t)
(use "Truth")
(use "nBd")
(use "NatLeTrans" (pt "(RealLim xs M)mod p"))
(simp "KDef")
(use "Truth")
(use "mBd")
;; ?^17:Mon((RealLim xs M)mod)
(intro 0)
(assume "p" "q" "p<=q")
(ng #t)
(use "NatLeMonMax")
(use "MonElim")
(use "MonM")
(use "p<=q")
(simp "PosToNatLe")
(use "p<=q")
;; Proof finished.
;; (cp)
(save "RealLimReal")

;; RealCompleteAux3 (was RealCauchyConvMod)
(set-goal "all ass,Ns,xs,M,bs,K,x(
 all n xs n eqd RealConstr(ass n)(Ns n) ->
 RealCauchy xs M ->
 all n bs n=ass n(Ns n(cNatPos n)) ->
 all q K q=M(PosS q)max PosS(PosS q) ->
 x===RealConstr bs K ->
 all p,n(M p<=n -> abs(xs n+ ~x)<<=(1#2**p)))")
(assume "ass" "Ns" "xs" "M" "bs" "K" "x" "xsDef" "CxsM" "bsDef"
	"KDef" "xEq" "p" "n" "nBd")
(assert "all n Real(xs n)")
(use "RealCauchyToReals" (pt "M"))
(use "CxsM")
(assume  "Rxs")
(use "RealLeAllPlusToLe")
(autoreal)
(assume "q")
;; ?^10:abs(xs n+ ~x)<<=RealPlus(1#2**p)(1#2**q)
(defnc "m" "(M p)max(PosS q max K(PosS q))")
(simpreal (pf "xs n+ ~x===xs n+ ~(xs m)+((xs m)+ ~x)"))
(use "RealLeTrans" (pt "abs(xs n+ ~(xs m))+abs(xs m+ ~x)"))
(use "RealLeAbsPlus")
(autoreal)
(use "RealLeMonPlusTwo")
;; 24,25
;; ?^24:abs(xs n+ ~(xs m))<<=(1#2**p)
(assert "RCauchy xs M")
(use "RealCauchyToRCauchy")
(use "CxsM")
(assume "RCxsM")
(use "RCauchyElim" (pt "M"))
(use "RCxsM")
(use "nBd")
(simp "mDef")
(use "NatMaxUB1")
;; ?^25:abs(xs m+ ~x)<<=(1#2**q)
(simpreal (pf "(1#2**q)===RealPlus(1#2**PosS q)(1#2**PosS q)"))
;; 34,35
;; ?^34:(1#2**q)===RealPlus(1#2**PosS q)(1#2**PosS q) will be provable by
;; RatPlusHalfExpPosS
(simpreal (pf "xs m+ ~x===xs m+RealUMinus(bs m)+(bs m+ ~x)"))
(use "RealLeTrans" (pt "abs(xs m+RealUMinus(bs m))+abs(bs m+ ~x)"))
(use "RealLeAbsPlus")
(autoreal)
(use "RealLeMonPlusTwo")
;; ?^42:abs(xs m+ ~(bs m))<<=(1#2**PosS q)
(simpreal "RealPlusComm")
(simpreal "<-" "RealAbsUMinus")
(simpreal "RealUMinusPlus")
(simpreal "RealUMinusUMinus")
;; ?^52:abs(bs m+ ~(xs m))<<=(1#2**PosS q)
(use "RealLeTrans" (pt "RealConstr([n](1#2**m))([p]Zero)"))
(use "RealCompleteAux1" (pt "ass") (pt "Ns"))
(use "xsDef")
(use "Rxs")
(use "bsDef")
;; ?^55:(1#2**m)<<=(1#2**PosS q)
(use "RatLeToRealLe")
(simp "RatLe0CompRule")
(simp "IntTimes2RewRule")
(simp "IntTimes2RewRule")
(simp "IntLe4CompRule")
(use "PosLeMonPosExp")
(simp "mDef")
(use "NatLeTrans" (pt "PosS q max K(PosS q)"))
(use "NatMaxUB1")
(use "NatMaxUB2")
(autoreal)
;; ?^43:abs(bs m+ ~x)<<=(1#2**PosS q)
(simpreal "xEq")
(use "RatCauchyConvMod")
(autoreal)
(simp "mDef")
(use "NatLeTrans" (pt "PosS q max K(PosS q)"))
(use "NatMaxUB2")
(use "NatMaxUB2")
;; ?^37:xs m+ ~x===xs m+ ~(bs m)+(bs m+ ~x)
(use "RealPlusInsert")
(autoreal)
;; ?^35:(1#2**q)===RealPlus(1#2**PosS q)(1#2**PosS q)
(simpreal "<-" "RatPlusRealPlus")
(use "RatEqvToRealEq")
(simprat "RatPlusHalfExpPosS")
(use "Truth")
;; ?^19:xs n+ ~x===xs n+ ~(xs m)+(xs m+ ~x)
(use "RealPlusInsert")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealCompleteAux3")

;; Every Cauchy sequence xs of reals with monotone modulus M converges
;; with the same modulus M to its limit RealLim xs M

;; RealComplete
(set-goal "all xs,M(RealCauchy xs M -> 
 all p,n(M p<=n -> abs(xs n+ ~(cRLim xs M))<<=(1#2**p)))")
(assume "xs" "M" "RC")

(assert "all n Real(xs n)")
(use "RealCauchyToReals" (pt "M"))
(use "RC")
;; Assertion proved.
(assume "Rxs")

(assert "Mon M")
(use "RealCauchyToMon" (pt "xs"))
(use "RC")
;; Assertion proved.
(assume "MonM")

(assert "RCauchy xs M")
(use "RealCauchyToRCauchy")
(use "RC")
;; Assertion proved.
(assume "RCxsM")

;; Introduce assDef
(assert "exl ass all n ass n eqd(xs n)seq")
(intro 0 (pt "[n](xs n)seq"))
(assume "n1")
(use "InitEqD")
(assume "assEx")
(by-assume "assEx" "ass" "assDef")

;; Introduce NsDef
(assert "exl Ns all n Ns n eqd(xs n)mod")
(intro 0 (pt "[n](xs n)mod"))
(assume "n1")
(use "InitEqD")
(assume "NsEx")
(by-assume "NsEx" "Ns" "NsDef")

;; Introduce xsChar
(assert "all n xs n eqd RealConstr(ass n)(Ns n)")
(assume "n1")
(simp "assDef")
(simp "NsDef")
(cases (pt "xs n1"))
(ng #t)
(assume "as" "M1" "Useless")
(use "InitEqD")
(assume "xsChar")

;; Introduce bsDef
(assert "exl bs all n bs n =ass n(Ns n(cNatPos n))")
(intro 0 (pt "[n]ass n(Ns n(cNatPos n))"))
(assume "n1")
(use "Truth")
(assume "bsEx")
(by-assume "bsEx" "bs" "bsDef")

;; Introduce KDef
(assert "exl K all p K p=M(PosS p)max PosS(PosS p)")
(intro 0 (pt "[p]M(PosS p)max PosS(PosS p)"))
(assume "p1")
(use "Truth")
(assume "KEx")
(by-assume "KEx" "K" "KDef")

;; ?^55:all p,n(M p<=n -> abs(xs n+ ~(cRLim xs M))<<=(1#2**p))
(assume "p" "n")
(use "RealCompleteAux3" (pt "ass") (pt"Ns") (pt "bs") (pt "K"))
(use "xsChar")
(use "RC")
(use "bsDef")
(use "KDef")
;; ?^61:cRLim xs M===RealConstr bs K
(simp "RLimExFree")
;; ?^62:RealLim xs M===RealConstr bs K
(use "RealSeqEqToEq" (pt "Zero"))
(simp "<-" "RLimExFree")
(use "RealLimReal")
(use "RC")
;; ?^64:Real(RealConstr bs K)
(intro 0)
(ng #t)
(intro 0)
(assume "p1" "n1" "m1" "n1Bd" "m1Bd")
(use "RealLeToRatLe")
(use "RealCompleteAux2" (pt "ass") (pt "Ns") (pt "xs") (pt "M") (pt "K"))
(use "Rxs")
(use "RCauchyElim")
(use "RCxsM")
(use "xsChar")
(use "bsDef")
(use "KDef")
(use "n1Bd")
(use "m1Bd")
(intro 0)
(assume "p1" "q1" "p1<=q1")
(ng #t)
(simp "KDef")
(simp "KDef")
(use "NatLeMonMax")
(use "MonElim")
(use "MonM")
(use "p1<=q1")
(simp "PosToNatLe")
(use "p1<=q1")
;; ?^65:all n(Zero<=n -> (RealLim xs M)seq n==(RealConstr bs K)seq n)
(assume "n1" "Useless")
(ng #t)
(simp "xsChar")
(ng #t)
(simp "bsDef")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealComplete")

;; We reformulate RealComplete using the predicate RealConvLim

(add-ids
 (list (list "RConvLim"
	     (make-arity (py "nat=>rea") (py "rea") (py "pos=>nat"))))
 '("all xs,x,M(
    all p,n(M p<=n -> abs(xs n+ ~x)<<=(1#2**p)) -> RConvLim xs x M)"
   "RConvLimIntro"))

;; RConvLimElim
(set-goal "all xs,x,M(
 RConvLim xs x M -> all p,n(M p<=n -> abs(xs n+ ~x)<<=(1#2**p)))")
(assume "xs" "x" "M" "CxsxM")
(elim "CxsxM")
(auto)
;; Proof fnished.
;; (cp)
(save "RConvLimElim")

(add-ids
 (list (list "RealConvLim"
	     (make-arity (py "nat=>rea") (py "rea") (py "pos=>nat"))))
 '("all xs,x,M(all n Real(xs n) -> Real x -> Mon M -> RConvLim xs x M ->
               RealConvLim xs x M)" "RealConvLimIntro"))

;; RealConvLimElim1
(set-goal "all xs,x,M(RealConvLim xs x M -> all n Real(xs n))")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealConvLimElim1")

;; RealConvLimElim2
(set-goal "all xs,x,M(RealConvLim xs x M -> Real x)")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealConvLimElim2")

;; RealConvLimToMon
(set-goal "all xs,x,M(RealConvLim xs x M -> Mon M)")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealConvLimToMon")

;; RealConvLimToRConvLim
(set-goal "all xs,x,M(RealConvLim xs x M -> RConvLim xs x M)")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealConvLimToRConvLim")

;; RealCompleteCor
(set-goal "all xs,M(RealCauchy xs M -> RealConvLim xs(cRLim xs M)M)")
(assume "xs" "M" "RC")
(intro 0)
;; 3-6
(use "RealCauchyToReals" (pt "M"))
(use "RC")
;; 4
(use "RealLimReal")
(use "RC")
;; 5
(use "RealCauchyToMon" (pt "xs"))
(use "RC")
;; ?^6:RConvLim xs(cRLim xs M)M
(intro 0)
(use "RealComplete")
(use "RC")
;; Proof finished.
;; (cp)
(save "RealCompleteCor")

;; We add further properties of RealConvLim

;; This section begins with RealConvLimLe RealConvLimUniq (was
;; RealConvLimEq) moved here from rea.scm.  Then we take material from
;; rseq.scm until RealConvLimTimesConstL

;; 2022-12-28.  The following should be done in rea.scm already.

(add-var-name "zs" (py "nat=>rea"))

;; We prove further properties of RealConvLim.

;; RealConvLimLe
(set-goal "all x,y,xs,ys,M,N(
 all n xs n<<=ys n -> RealConvLim xs x M -> RealConvLim ys y N -> x<<=y)")
(assume "x" "y" "xs" "ys" "M" "N" "LeHyp" "xsConv" "ysConv")
(use "RealLeAllPlusToLe")
(autoreal)
;; ?^5:all p x<<=y+(1#2**p)
(assume "p")
;; Idea: for n := M(PosS p)max N(PosS p) we have x<<=
;; xs n+(1#2**PosS p)<<=
;; ys n+(1#2**PosS p)<<=
;; y+(1#2**PosS p)+(1#2**PosS p)<<=
;; y+(1#2**p)

(defnc "n" "M(PosS p)max N(PosS p)")
(use "RealLeTrans" (pt "xs n+(1#2**PosS p)"))
;; ?^14:x<<=xs n+(1#2**PosS p)
(use "RealLeAbsMinus2")
(autoreal)
(use "RConvLimElim" (pt "M"))
(use "RealConvLimToRConvLim")
(use "xsConv")
(simp "nDef")
(use "NatMaxUB1")
;; ?^15:xs n+(1#2**PosS p)<<=y+(1#2**p)
(use "RealLeTrans" (pt "ys n+(1#2**PosS p)"))
(use "RealLeMonPlus")
(autoreal)
(use "LeHyp")
;; ?^24:ys n+(1#2**PosS p)<<=y+(1#2**p)
(use "RealLeTrans" (pt "y+(1#2**PosS p)+(1#2**PosS p)"))
(use "RealLeMonPlus")
(autoreal)
;; ?^30:ys n<<=y+(1#2**PosS p)
(use "RealLeAbsMinus1")
(autoreal)
(use "RConvLimElim" (pt "N"))
(use "RealConvLimToRConvLim")
(use "ysConv")
(simp "nDef")
(use "NatMaxUB2")
;; ?^28:y+(1#2**PosS p)+(1#2**PosS p)<<=y+(1#2**p)
(simpreal "<-" "RealPlusAssoc")
(use "RealLeMonPlusR")
(autoreal)
(use "RatLeToRealLe")
(simprat
 (pf "(2**PosS p+2**PosS p#2**PosS p*2**PosS p)==(1#2**PosS p)+(1#2**PosS p)"))
(simprat "RatPlusHalfExpPosS")
(use "Truth")
(use "Truth")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealConvLimLe")

;; RealConvLimEq
(set-goal "all x,y,xs,ys,M,N(
 all n xs n===ys n -> RealConvLim xs x M -> RealConvLim ys y N -> x===y)")
(assume "x" "y" "xs" "ys" "M" "N" "EqHyp" "xsConv" "ysConv")
(use "RealLeAntiSym")
;; 3,4
(use "RealConvLimLe" (pt "xs") (pt "ys") (pt "M") (pt "N"))
(assume "n")
(use "RealEqElim0")
(use "EqHyp")
(use "xsConv")
(use "ysConv")
;; 4
(use "RealConvLimLe" (pt "ys") (pt "xs") (pt "N") (pt "M"))
(assume "n")
(use "RealEqElim1")
(use "EqHyp")
(use "ysConv")
(use "xsConv")
;; Proof finished.
;; (cp)
(save "RealConvLimEq")

;; RCauchyCompat
(set-goal "all xs,M,ys,N(
     all n xs n===ys n -> all p M p=N p -> RCauchy xs M -> RCauchy ys N)")
(assume "xs" "M" "ys" "N" "xs=ys" "M=N" "CxsM")
(intro 0)
(assume "p" "n" "m" "nBd" "mBd")
(simpreal "<-" "xs=ys")
(simpreal "<-" "xs=ys")
(use "RCauchyElim" (pt "M"))
(use "CxsM")
(simp "M=N")
(use "nBd")
(simp "M=N")
(use "mBd")
;; Proof finished.
;; (cp)
(save "RCauchyCompat")

;; MonCompat
(set-goal "all M,N(all p M p=N p -> Mon M -> Mon N)")
(assume "M" "N" "M=N" "MonM")
(intro 0)
(assume "p" "q" "p<=q")
(simp "<-" "M=N")
(simp "<-" "M=N")
(use "MonElim")
(use "MonM")
(use "p<=q")
;; Proof finished.
;; (cp)
(save "MonCompat")

;; RealConvLimUniq
(set-goal "all xs,y,M,z,N(RealConvLim xs y M -> RealConvLim xs z N -> y===z)")
(assume "xs" "y" "M" "z" "N" "xsyConv" "xszConv")
(use "RealConvLimEq" (pt "xs") (pt "xs") (pt "M") (pt "N"))
(inst-with-to "RealConvLimElim1" (pt "xs") (pt "y") (pt "M") "xsyConv" "Rxs")
(assume "n")
(use "RealEqRefl")
(use "Rxs")
(use "xsyConv")
(use "xszConv")
;; Proof finished.
;; (cp)
(save "RealConvLimUniq")

;; Using RealConvLimUniq and RealCompleteCor we prove

;; RealLimConst
(set-goal "all x,M(Real x -> Mon M -> cRLim([n]x)M===x)")
(assume "x" "M" "Rx" "MonM")
(use "RealConvLimUniq" (pt "[n]x") (pt "M") (pt "M"))
;; 3,4
(use "RealCompleteCor")
(intro 0)
;; 6-8
(assume "n")
(use "Rx")
;; 7
(use "MonM")
;; ?^8:RCauchy([n]x)M
(intro 0)
(ng #t)
(assume "p" "n" "m" "nBd" "mBd")
(simpreal "RealPlusMinusZero")
(use "RatLeToRealLe")
(use "Truth")
(use "Rx")
;; ?^4:RealConvLim([n]x)x M
(intro 0)
;; 16-18
(assume "n")
(use "Rx")
;; 17
(use "Rx")
;; 18
(use "MonM")
;; 19
(intro 0)
(ng #t)
(assume "p" "n" "nBd")
(simpreal "RealPlusMinusZero")
(use "RatLeToRealLe")
(use "Truth")
(use "Rx")
;; Proof finished.
;; (cp)
(save "RealLimConst")

;; RConvLimCompat
(set-goal "all xs,x,M,ys,y,N(all n(xs n===ys n) -> x===y -> all p(M p=N p) ->
 RConvLim xs x M -> RConvLim ys y N)")
(assume "xs" "x" "M" "ys" "y" "N" "xs=ys" "x=y" "M=N" "CxsxM")
(intro 0)
;; 3-6
(assume "p" "n" "nBd")
(simpreal "<-" "xs=ys")
(simpreal "<-" "x=y")
(use "RConvLimElim" (pt "M"))
(use "CxsxM")
(simp "M=N")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RConvLimCompat")

;; RealConvLimCompat
(set-goal "all xs,x,M,ys,y,N(all n(xs n===ys n) -> x===y -> all p(M p=N p) ->
 RealConvLim xs x M -> RealConvLim ys y N)")
(assume "xs" "x" "M" "ys" "y" "N" "xs=ys" "x=y" "M=N" "CxsxM")
(intro 0)
;; 3-6
(assume "n")
(autoreal)
;; ?^5:Mon N
(intro 0)
(assume "p" "q" "p<=q")
(simp "<-" "M=N")
(simp "<-" "M=N")
(use "MonElim")
(use "RealConvLimToMon" (pt "xs") (pt "x"))
(use "CxsxM")
(use "p<=q")
;; ?^6:RConvLim ys y N
(use "RConvLimCompat" (pt "xs") (pt "x") (pt "M"))
(auto)
(use "RealConvLimToRConvLim")
(use "CxsxM")
;; Proof finished.
;; (cp)
(save "RealConvLimCompat")

;; RConvLimMonLe
(set-goal "all xs,x,M,N(RConvLim xs x M -> Mon N -> all p M p<=N p -> 
 RConvLim xs x N)")
(assume "xs" "x" "M" "N" "CxsxM" "NMon" "M<=N")
(intro 0)
;; 3-6
(assume "p" "n" "nBd")
(use "RConvLimElim" (pt "M"))
(use "CxsxM")
(use "NatLeTrans" (pt "N p"))
(auto)
;; Proof finished.
;; (cp)
(save "RConvLimMonLe")

;; RealConvLimMonLe
(set-goal "all xs,x,M,N(RealConvLim xs x M -> Mon N -> all p M p<=N p -> 
 RealConvLim xs x N)")
(assume "xs" "x" "M" "N" "CxsxM" "NMon" "M<=N")
(intro 0)
;; 3-6
(use "RealConvLimElim1" (pt "x") (pt "M"))
(use "CxsxM")
(autoreal)
;; 5
(use "NMon")
;; ?^6:RConvLim xs x N
(use "RConvLimMonLe" (pt "M"))
(use "RealConvLimToRConvLim")
(auto)
;; Proof finished.
;; (cp)
(save "RealConvLimMonLe")

;; RealConvLimPlusConstR
(set-goal "all xs,x,M,y(RealConvLim xs x M -> Real y ->
 RealConvLim([n]xs n+y)(x+y)M)")
(assume "xs" "x" "M" "y" "CxsxM" "Ry")
(intro 0)
;; 3-6
(assume "n")
(ng #t)
(autoreal)
;; ?^5:Mon M
(use "RealConvLimToMon" (pt "xs") (pt "x"))
(use "CxsxM")
;; 6
(ng #t)
;; ?^10:RConvLim([n]xs n+y)(x+y)M
(intro 0)
(assume "p" "n" "nBd")
(simpreal (pf "x+y===y+x"))
(simpreal "RealUMinusPlus")
(ng #t)
(simpreal (pf "xs n+y+(~y+ ~x)===xs n+(y+ ~y+ ~x)"))
(simpreal "RealPlusMinusZero")
(simpreal "RealZeroPlus")
;; ?^23:abs(xs n+ ~x)<<=(1#2**p)
(use "RConvLimElim" (pt "M"))
(use "RealConvLimToRConvLim")
(use "CxsxM")
(use "nBd")
(autoreal)
;; ?^20:xs n+y+(~y+ ~x)===xs n+(y+ ~y+ ~x)
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(use "RealEqRefl")
(autoreal)
(use "RealPlusComm")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealConvLimPlusConstR")

;; RealConvLimPlusConstL
(set-goal "all xs,x,M,y(RealConvLim xs x M -> Real y ->
 RealConvLim([n]y+xs n)(y+x)M)")
(assume "xs" "x" "M" "y" "CxsxM" "Ry")
(use "RealConvLimCompat" (pt "[n]xs n+y") (pt "x+y") (pt "M"))
;; 3-6
(ng #t)
(assume "n")
(use "RealPlusComm")
(autoreal)
;; 4
(use "RealPlusComm")
(autoreal)
;; 5
(auto)
;; 6
(use "RealConvLimPlusConstR")
(auto)
;; Proof finished.
;; (cp)
(save "RealConvLimPlusConstL")

;; RealConvLimPlus
(set-goal "all xs,x,M,ys,y,N(
 RealConvLim xs x M -> 
 RealConvLim ys y N ->
 RealConvLim([n]xs n+ys n)(x+y)([p]M(PosS p)max N(PosS p)))")
(assume "xs" "x" "M" "ys" "y" "N" "xsxConv" "ysyConv")
(intro 0)
;; 3-6
;; ?^3:all n Real(([n0]xs n0+ys n0)n)
(assume "n")
(ng #t)
;; ?^8:Real(xs n+ys n)
(autoreal)
;; ?^5:Mon([p]M(PosS p)max N(PosS p))
(intro 0)
(ng #t)
(assume "p" "q" "p<=q")
(use "NatLeMonMax")
(use "MonElim")
(use "RealConvLimToMon" (pt "xs") (pt "x"))
(use "xsxConv")
(use "p<=q")
(use "MonElim")
(use "RealConvLimToMon" (pt "ys") (pt "y"))
(use "ysyConv")
(use "p<=q")
;; ?^6:RConvLim([n]xs n+ys n)(x+y)([p]M(PosS p)max N(PosS p))
(intro 0)
(assume "p" "n")
(ng #t)
;; ?^22:M(PosS p)max N(PosS p)<=n -> abs(xs n+ys n+ ~(x+y))<<=(1#2**p)
(assume "nBd")
(simpreal (pf "xs n+ys n+ ~(x+y)===xs n+ ~x+(ys n+ ~y)"))
;; 24,25
(use "RealLeTrans" (pt "abs(xs n+ ~x)+abs(ys n+ ~y)"))
(use "RealLeAbsPlus")
(autoreal)
;; ?^27:abs(xs n+ ~x)+abs(ys n+ ~y)<<=(1#2**p)
(use "RealLeTrans" (pt "RealPlus(1#2**PosS p)(1#2**PosS p)"))
(use "RealLeMonPlusTwo")
;; 32,33
(use "RConvLimElim" (pt "M"))
(use "RealConvLimToRConvLim")
(use "xsxConv")
(use "NatLeTrans" (pt "M(PosS p)max N(PosS p)"))
(use "NatMaxUB1")
(use "nBd")
;; ?^33:abs(ys n+ ~y)<<=(1#2**PosS p)
(use "RConvLimElim" (pt "N"))
(use "RealConvLimToRConvLim")
(use "ysyConv")
(use "NatLeTrans" (pt "M(PosS p)max N(PosS p)"))
(use "NatMaxUB2")
(use "nBd")
;; ?^31:RealPlus(1#2**PosS p)(1#2**PosS p)<<=(1#2**p)
(use "RatLeToRealLe")
(simprat
 (pf "(2**PosS p+2**PosS p#2**PosS p*2**PosS p)==(1#2**PosS p)+(1#2**PosS p)"))
(simprat "RatPlusHalfExpPosS")
(use "Truth")
(use "Truth")
;; ?^25:xs n+ys n+ ~(x+y)===xs n+ ~x+(ys n+ ~y)
(simpreal "RealUMinusPlus")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealConvLimPlus")

;; RealConvLimUMinus
(set-goal "all xs,x,M(RealConvLim xs x M -> RealConvLim([n]~(xs n))(~x)M)")
(assume "xs" "x" "M" "xsxConv")
(intro 0)
;; 3-6
(assume "n")
(ng #t)
(autoreal)
;; ?^5:Mon M
(use "RealConvLimToMon" (pt "xs") (pt "x"))
(use "xsxConv")
;; ?^6:RConvLim([n]~(xs n))(~x)M
(intro 0)
;; ?^10:all p,n(M p<=n -> abs(([n0]~(xs n0))n+ ~ ~x)<<=(1#2**p))
(assume "p" "n" "nBd")
(ng #t)
;; ?^12:abs(~(xs n)+ ~ ~x)<<=(1#2**p)
(simpreal "<-" "RealUMinusPlus")
(simpreal "RealAbsUMinus")
(use "RConvLimElim" (pt "M"))
(use "RealConvLimToRConvLim")
(use "xsxConv")
(use "nBd")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealConvLimUMinus")

;; RealConvLimTimesConstR
(set-goal "all xs,x,M,y,q(RealConvLim xs x M -> Real y -> abs y<<=2**q ->
 RealConvLim([n]xs n*y)(x*y)([p]M(p+q)))")
(assume "xs" "x" "M" "y" "q" "CxsxM" "Ry" "yBd")
(intro 0)
;; 3-6
(assume "n")
(ng #t)
(autoreal)
;; ?^5:Mon([p]M(p+q))
(intro 0)
(assume "p" "r" "p<=r")
(ng #t)
(use "MonElim")
(use "RealConvLimToMon" (pt "xs") (pt "x"))
(use "CxsxM")
(use "p<=r")
;; 6
(intro 0)
(ng #t)
(assume "p" "n" "nBd")
(simpreal "<-" "RealTimesUMinusId")
(simpreal "<-" "RealTimesPlusDistrLeft")
(simpreal "RealAbsTimes")
(use "RealLeTrans" (pt "RealTimes(1#2**(p+q))(2**q)"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealLeZeroAbs")
(autoreal)
;; ?^32:abs(xs n+ ~x)<<=(1#2**(p+q))
(use "RConvLimElim" (pt "M"))
(use "RealConvLimToRConvLim")
(use "CxsxM")
(use "nBd")
(use "yBd")
;; ?^29:RealTimes(1#2**(p+q))(2**q)<<=(1#2**p)
(use "RatLeToRealLe")
(ng #t)
(simp "PosExpTwoPosPlus")
(simp "PosPlusComm")
(use "Truth")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealConvLimTimesConstR")

;; RealConvLimTimesConstL
(set-goal "all xs,x,M,y,q(RealConvLim xs x M -> Real y -> abs y<<=2**q ->
 RealConvLim([n]y*xs n)(y*x)([p]M(p+q)))")
(assume "xs" "x" "M" "y" "q" "CxsxM" "Ry" "yBd")
(use "RealConvLimCompat" (pt "[n]xs n*y") (pt "x*y") (pt "[p]M(p+q)"))
;; 3-6
(ng #t)
(assume "n")
(use "RealTimesComm")
(autoreal)
;; 4
(use "RealTimesComm")
(autoreal)
;; 5
(auto)
;; 6
(use "RealConvLimTimesConstR")
(auto)
;; Proof finished.
;; (cp)
(save "RealConvLimTimesConstL")

;; 2023-01-12.  RConvLimTimes reformulated s.t. the modulus is symmetric.

;; RConvLimTimes
(set-goal "all xs,x,M,ys,y,N,p,q,K(
 all n Real(xs n) ->
 all n Real(ys n) ->
 Real x ->
 Real y -> 
 RConvLim xs x M ->
 RConvLim ys y N ->
 all n(abs(xs n)<<=2**p) ->
 abs y<<=2**q ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RConvLim([n]xs n*ys n)(x*y)K)")
(assume "xs" "x" "M" "ys" "y" "N" "p" "q" "K" "Rxs" "Rys" "Rx" "Ry"
	"CxsxM" "CysyN" "xsBd" "yBd" "KDef")
(intro 0)
(assume "r" "n" "nBd")
(bpe-ng #t)
;; ?^5:abs(xs n*ys n+ ~(x*y))<<=(1#2**r)
(simpreal (pf "xs n*ys n+ ~(x*y)===xs n*(ys n)+ ~(xs n*y)+(xs n*y+ ~(x*y))"))
;; 6,7
(use "RealLeTrans" (pt "abs(xs n*ys n+ ~(xs n*y))+abs(xs n*y+ ~(x*y))"))
(use "RealLeAbsPlus")
(autoreal)
;; ?^9:abs(xs n*ys n+ ~(xs n*y))+abs(xs n*y+ ~(x*y))<<=(1#2**r)
(use "RealLeTrans" (pt "RealPlus(1#2**PosS r)(1#2**PosS r)"))
(use "RealLeMonPlusTwo")
;; 14,15
(simpreal "<-" "RealTimesIdUMinus")
(simpreal "<-" "RealTimesPlusDistr")
;; ?^19:abs(xs n*(ys n+ ~y))<<=(1#2**PosS r)
(simpreal "RealAbsTimes")
(use "RealLeTrans" (pt "(2**p)*abs(ys n+ ~y)"))
;; 26,27
;; ?^26:abs(xs n)*abs(ys n+ ~y)<<=2**p*abs(ys n+ ~y)
(use "RealLeMonTimes")
(use "RealLeZeroAbs")
(autoreal)
;; ?^29:abs(xs n)<<=2**p
(use "xsBd")
;; ?^27:2**p*abs(ys n+ ~y)<<=(1#2**PosS r)
(use "RealLeTrans" (pt "RealTimes(2**p)(1#2**(p+r+1))"))
;; 31,32
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
(use "RConvLimElim" (pt "N"))
(use "CysyN")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB1")
(use "nBd")
;; 32
(use "RatLeToRealLe")
(simp "<-" "PosPlus0CompRule")
(ng #t)
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlusAssoc")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(use "Truth")
(autoreal)
;; ?^15:abs(xs n*y+ ~(x*y))<<=(1#2**PosS r)
(simpreal "<-" "RealTimesUMinusId")
(simpreal "<-" "RealTimesPlusDistrLeft")
;; ?^56:abs((xs n+ ~x)*y)<<=(1#2**PosS r)
(simpreal "RealAbsTimes")
;; ?^60:abs(xs n+ ~x)*abs y<<=(1#2**PosS r)
(use "RealLeTrans" (pt "abs(xs n+ ~x)*(2**q)"))
;; 63,64
;; ?^63:abs(xs n+ ~x)*abs y<<=abs(xs n+ ~x)*2**q
(use "RealLeMonTimesR")
(use "RealLeZeroAbs")
(autoreal)
(use "yBd")
;; ?^64:abs(xs n+ ~x)*2**q<<=(1#2**PosS r)
(use "RealLeTrans" (pt "RealTimes(1#2**(q+r+1))(2**q)"))
;; 68,69
(use "RealLeMonTimes")
(use "RatLeToRealLe")
(use "Truth")
;; ?^71:abs(xs n+ ~x)<<=(1#2**(q+r+1))
(use "RConvLimElim" (pt "M"))
(use "CxsxM")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB2")
(use "nBd")
;; 69
(use "RatLeToRealLe")
(simp "<-" "PosPlus0CompRule")
(ng #t)
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlusAssoc")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(use "Truth")
(autoreal)
;; ?^13:RealPlus(1#2**PosS r)(1#2**PosS r)<<=(1#2**r)
(simpreal "RealPlusHalfExpPosS")
(use "RatLeToRealLe")
(use "Truth")
;; ?^7:xs n*ys n+ ~(x*y)===xs n*ys n+ ~(xs n*y)+(xs n*y+ ~(x*y))
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal (pf "~(xs n*y)+xs n*y===xs n*y+ ~(xs n*y)"))
(simpreal "RealPlusMinusZero")
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
(use "RealEqSym")
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RConvLimTimes")

;; 2023-02-16.  RConvLimTimesSym symmetric version of RConvLimTimes

;; RConvLimTimesSym
(set-goal "all xs,x,M,ys,y,N,p,q,K(
 all n Real(xs n) ->
 all n Real(ys n) ->
 Real x ->
 Real y -> 
 RConvLim xs x M ->
 RConvLim ys y N ->
 all n(abs(xs n)<<=2**p) ->
 all n(abs(ys n)<<=2**q) ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RConvLim([n]xs n*ys n)(x*y)K)")
(assume "xs" "x" "M" "ys" "y" "N" "p" "q" "K" "Rxs" "Rys" "Rx" "Ry"
	"CxsxM" "CysyN" "xsBd" "ysBd" "KDef")
(intro 0)
(assume "r" "n" "nBd")
(bpe-ng #t)
;; ?^5:abs(xs n*ys n+ ~(x*y))<<=(1#2**r)
(simpreal (pf "xs n*ys n+ ~(x*y)===xs n*(ys n)+ ~(xs n*y)+(xs n*y+ ~(x*y))"))
;; 6,7
(use "RealLeTrans" (pt "abs(xs n*ys n+ ~(xs n*y))+abs(xs n*y+ ~(x*y))"))
(use "RealLeAbsPlus")
(autoreal)
;; ?^9:abs(xs n*ys n+ ~(xs n*y))+abs(xs n*y+ ~(x*y))<<=(1#2**r)
(use "RealLeTrans" (pt "RealPlus(1#2**PosS r)(1#2**PosS r)"))
(use "RealLeMonPlusTwo")
;; 14,15
(simpreal "<-" "RealTimesIdUMinus")
(simpreal "<-" "RealTimesPlusDistr")
;; ?^19:abs(xs n*(ys n+ ~y))<<=(1#2**PosS r)
(simpreal "RealAbsTimes")
(use "RealLeTrans" (pt "(2**p)*abs(ys n+ ~y)"))
;; 26,27
;; ?^26:abs(xs n)*abs(ys n+ ~y)<<=2**p*abs(ys n+ ~y)
(use "RealLeMonTimes")
(use "RealLeZeroAbs")
(autoreal)
;; ?^29:abs(xs n)<<=2**p
(use "xsBd")
;; ?^27:2**p*abs(ys n+ ~y)<<=(1#2**PosS r)
(use "RealLeTrans" (pt "RealTimes(2**p)(1#2**(p+r+1))"))
;; 31,32
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
(use "RConvLimElim" (pt "N"))
(use "CysyN")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB1")
(use "nBd")
;; 32
(use "RatLeToRealLe")
(simp "<-" "PosPlus0CompRule")
(ng #t)
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlusAssoc")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(use "Truth")
(autoreal)
;; ?^15:abs(xs n*y+ ~(x*y))<<=(1#2**PosS r)
(simpreal "<-" "RealTimesUMinusId")
(simpreal "<-" "RealTimesPlusDistrLeft")
;; ?^56:abs((xs n+ ~x)*y)<<=(1#2**PosS r)
(simpreal "RealAbsTimes")
;; ?^60:abs(xs n+ ~x)*abs y<<=(1#2**PosS r)
(use "RealLeTrans" (pt "abs(xs n+ ~x)*(2**q)"))
;; 63,64
;; ?^63:abs(xs n+ ~x)*abs y<<=abs(xs n+ ~x)*2**q
(use "RealLeMonTimesR")
(use "RealLeZeroAbs")
(autoreal)
;; ?^66:abs y<<=2**q
(use "RealLeAllPlusToLe")
(autoreal)
(assume "p0")
;; ?^71:abs y<<=RealPlus(2**q)(1#2**p0)
;; Need n0 such that abs(ys n0+ ~y)<<=(1#2**p0).  Take (M p0)
;; (pp "RConvLimElim")
(assert "abs(ys(N p0)+ ~y)<<=(1#2**p0)")
(use "RConvLimElim" (pt "N"))
(use "CysyN")
(use "Truth")
;; Assertion proved.
(assume "Assertion")
(use "RealLeTrans" (pt "abs(ys(N p0))+abs(~(ys(N p0)+ ~y))"))
(use "RealLeTrans" (pt "abs(ys(N p0)+ ~(ys(N p0)+ ~y))"))
(simpreal "RealUMinusPlus")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusMinusZero")
(simpreal "RealZeroPlus")
(simpreal "RealUMinusUMinus")
(use "RealLeRefl")
(autoreal)
(use "RealLeAbsPlus")
(autoreal)
(use "RealLeMonPlusTwo")
(use "ysBd")
(simpreal "RealAbsUMinus")
(use "RConvLimElim" (pt "N"))
(use "CysyN")
(use "Truth")
(autoreal)
;; ?^64:abs(xs n+ ~x)*2**q<<=(1#2**PosS r)
(use "RealLeTrans" (pt "RealTimes(1#2**(q+r+1))(2**q)"))
;; 103,104
(use "RealLeMonTimes")
(use "RatLeToRealLe")
(use "Truth")
;; ?^106:abs(xs n+ ~x)<<=(1#2**(q+r+1))
(use "RConvLimElim" (pt "M"))
(use "CxsxM")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB2")
(use "nBd")
;; 104
(use "RatLeToRealLe")
(simp "<-" "PosPlus0CompRule")
(ng #t)
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlus0CompRule")
(simp "<-" "PosPlusAssoc")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(simp "PosToNatPlus")
(simp "<-" "PosExpTwoNatPlus")
(use "Truth")
(autoreal)
;; ?^13:RealPlus(1#2**PosS r)(1#2**PosS r)<<=(1#2**r)
(simpreal "RealPlusHalfExpPosS")
(use "RatLeToRealLe")
(use "Truth")
;; ?^7:xs n*ys n+ ~(x*y)===xs n*ys n+ ~(xs n*y)+(xs n*y+ ~(x*y))
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal (pf "~(xs n*y)+xs n*y===xs n*y+ ~(xs n*y)"))
(simpreal "RealPlusMinusZero")
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
(use "RealEqSym")
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RConvLimTimesSym")

;; RealConvLimTimes
(set-goal "all xs,x,M,ys,y,N,p,q,K(
 RealConvLim xs x M -> RealConvLim ys y N ->
 all n(abs(xs n)<<=2**p) ->
 abs y<<=2**q ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RealConvLim([n]xs n*ys n)(x*y)K)")
(assume "xs" "x" "M" "ys" "y" "N" "p" "q" "K"
	"CxsxM" "CysyN" "xsBd" "yBd" "KDef")
(inst-with-to "RealConvLimElim1" (pt "xs") (pt "x") (pt "M") "CxsxM" "Rxs")
(inst-with-to "RealConvLimElim1" (pt "ys") (pt "y") (pt "N") "CysyN" "Rys")
(inst-with-to "RealConvLimElim2" (pt "xs") (pt "x") (pt "M") "CxsxM" "Rx")
(inst-with-to "RealConvLimElim2" (pt "ys") (pt "y") (pt "N") "CysyN" "Ry")
(inst-with-to "RealConvLimToMon" (pt "xs") (pt "x") (pt "M") "CxsxM" "MonM")
(inst-with-to "RealConvLimToMon" (pt "ys") (pt "y") (pt "N") "CysyN" "MonN")
(inst-with-to "RealConvLimToRConvLim" (pt "xs") (pt "x") (pt "M") "CxsxM" "RCxsx")
(inst-with-to "RealConvLimToRConvLim" (pt "ys") (pt "y") (pt "N") "CysyN" "RCysy")
(drop "CxsxM" "CysyN")
(intro 0)
;; 20-23
(assume "n")
(autoreal)
;; ?^22:Mon K
(intro 0)
(assume "p0" "q0" "p0<=q0")
(simp "KDef")
(simp "KDef")
(use "NatLeMonMax")
(use "MonElim")
(use "MonN")
(ng #t)
(use "p0<=q0")
(use "MonElim")
(use "MonM")
(ng #t)
(use "p0<=q0")
;; ?^23:RConvLim([n]xs n*ys n)(x*y)L
(use "RConvLimTimes" (pt "M") (pt "N") (pt "p") (pt "q"))
;; 37-46
(auto)
;; Proof finished.
;; (cp)
(save "RealConvLimTimes")

;; RealConvLimTimesSym
(set-goal "all xs,x,M,ys,y,N,p,q,K(
 RealConvLim xs x M -> RealConvLim ys y N ->
 all n(abs(xs n)<<=2**p) ->
 all n(abs(ys n)<<=2**q) ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RealConvLim([n]xs n*ys n)(x*y)K)")
(assume "xs" "x" "M" "ys" "y" "N" "p" "q" "K"
	"CxsxM" "CysyN" "xsBd" "ysBd" "KDef")
(inst-with-to "RealConvLimElim1" (pt "xs") (pt "x") (pt "M") "CxsxM" "Rxs")
(inst-with-to "RealConvLimElim1" (pt "ys") (pt "y") (pt "N") "CysyN" "Rys")
(inst-with-to "RealConvLimElim2" (pt "xs") (pt "x") (pt "M") "CxsxM" "Rx")
(inst-with-to "RealConvLimElim2" (pt "ys") (pt "y") (pt "N") "CysyN" "Ry")
(inst-with-to "RealConvLimToMon" (pt "xs") (pt "x") (pt "M") "CxsxM" "MonM")
(inst-with-to "RealConvLimToMon" (pt "ys") (pt "y") (pt "N") "CysyN" "MonN")
(inst-with-to "RealConvLimToRConvLim" (pt "xs") (pt "x") (pt "M") "CxsxM" "RCxsx")
(inst-with-to "RealConvLimToRConvLim" (pt "ys") (pt "y") (pt "N") "CysyN" "RCysy")
(drop "CxsxM" "CysyN")
(intro 0)
;; 20-23
(assume "n")
(autoreal)
;; ?^22:Mon K
(intro 0)
(assume "p0" "q0" "p0<=q0")
(simp "KDef")
(simp "KDef")
(use "NatLeMonMax")
(use "MonElim")
(use "MonN")
(ng #t)
(use "p0<=q0")
(use "MonElim")
(use "MonM")
(ng #t)
(use "p0<=q0")
;; ?^23:RConvLim([n]xs n*ys n)(x*y)L
(use "RConvLimTimesSym" (pt "M") (pt "N") (pt "p") (pt "q"))
;; 37-46
(auto)
;; Proof finished.
;; (cp)
(save "RealConvLimTimesSym")

;; RealCauchyCompat
(set-goal "all xs,M,ys,N(
     all n xs n===ys n -> all p M p=N p -> RealCauchy xs M -> RealCauchy ys N)")
(assume "xs" "M" "ys" "N" "xs=ys" "M=N" "CxsM")
(intro 0)
;; 3-5
;; ?^3:all n Real(ys n)
(assume "n")
(autoreal)
;; ?^4:Mon N
(use "MonCompat" (pt "M"))
(use "M=N")
(use "RealCauchyToMon" (pt "xs"))
(use "CxsM")
;; ?^5:RCauchy ys N
(use "RCauchyCompat" (pt "xs") (pt "M"))
(use "xs=ys")
(use "M=N")
(use "RealCauchyToRCauchy")
(use "CxsM")
;; Proof finished.
;; (cp)
(save "RealCauchyCompat")

;; 2023-03-30
;; RCauchyMon
(set-goal "all xs,M,N(all p M p<=N p -> RCauchy xs M -> RCauchy xs N)")
(assume "xs" "M" "N" "M<=N" "CxsM")
(intro 0)
(assume "p" "n" "m" "nBd" "mBd")
(use "RCauchyElim" (pt "M"))
(use "CxsM")
(use "NatLeTrans" (pt "N p"))
(use "M<=N")
(use "nBd")
(use "NatLeTrans" (pt "N p"))
(use "M<=N")
(use "mBd")
;; Proof finished.
;; (cp)
(save "RCauchyMon")

;; RealCauchyMon
(set-goal "all xs,M,N(all p M p<=N p -> Mon N -> 
 RealCauchy xs M -> RealCauchy xs N)")
(assume "xs" "M" "N" "M<=N" "MonN" "CxsM")
(intro 0)
(use "RealCauchyToReals" (pt "M"))
(use "CxsM")
(use "MonN")
(use "RCauchyMon" (pt "M"))
(use "M<=N")
(use "RealCauchyToRCauchy")
(use "CxsM")
;; Proof finished.
;; (cp)
(save "RealCauchyMon")

;; 2022-12-26
;; RCauchyAbs
(set-goal "all xs,M(
 all n Real(xs n) ->
 RCauchy xs M -> RCauchy([n]abs(xs n))M)")
(assume "xs" "M" "Rxs" "CxsM")
(intro 0)
(assume "p" "n" "m" "nBd" "mBd")
(ng #t)
(use "RealLeTrans" (pt "abs(xs n+ ~(xs m))"))
(use "RealLeAbsMinusAbs")
(autoreal)
(use "RCauchyElim" (pt "M"))
(auto)
;; Proof finished.
;; (cp)
(save "RCauchyAbs")

;; RealCauchyAbs
(set-goal "all xs,M(RealCauchy xs M -> RealCauchy([n]abs(xs n))M)")
(assume "xs" "M" "CxsM")
(inst-with-to "RealCauchyToReals" (pt "xs") (pt "M") "CxsM" "Rxs")
(inst-with-to "RealCauchyToMon" (pt "xs") (pt "M") "CxsM" "MonM")
(inst-with-to "RealCauchyToRCauchy" (pt "xs") (pt "M") "CxsM" "RCxsM")
(intro 0)
(assume "n")
(ng #t)
(autoreal)
(use "MonM")
(use "RCauchyAbs")
(use "Rxs")
(use "RCxsM")
;; Proof finished.
;; (cp)
(save "RealCauchyAbs")

;; RConvLimToRCauchy
(set-goal "all xs,x,M(all n Real(xs n) -> Real x -> 
 RConvLim xs x M -> RCauchy xs([p]M(PosS p)))")
(assume "xs" "x" "M" "Rxs" "Rx" "CxsxM")
(intro 0)
(assume "p" "n" "m")
(ng #t)
(assume "nBd" "mBd")
;; ?^6:abs(xs n+ ~(xs m))<<=(1#2**p)
(use "RealLeTrans" (pt "abs(xs n+ ~x)+abs(x+ ~(xs m))"))
(use "RealLeAbsMinus")
(use "Rxs")
(use "Rxs")
(use "Rx")
;; 8
(simpreal (pf "abs(x+ ~(xs m))===abs((xs m)+ ~x)"))
(use "RealLeTrans" (pt "RealPlus(1#2**PosS p)(1#2**PosS p)"))
;; 14,15
(use "RealLeMonPlusTwo")
;; 16,17
(use "RConvLimElim" (pt "M"))
(use "CxsxM")
(use "nBd")
;; 17
(use "RConvLimElim" (pt "M"))
(use "CxsxM")
(use "mBd")
;; 15
(simpreal "RealPlusHalfExpPosS")
(use "RatLeToRealLe")
(use "Truth")
;; 13
(use "RealAbsPlusUMinus")
(use "Rx")
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RConvLimToRCauchy")

;; RealConvLimToCauchy
(set-goal "all xs,x,M(RealConvLim xs x M -> RealCauchy xs([p]M(PosS p)))")
(assume "xs" "x" "M" "CxsxM")
(intro 0)
;; 3-5
(use "RealConvLimElim1" (pt "x") (pt "M"))
(use "CxsxM")
;; 4
(intro 0)
(assume "p" "q" "p<=q")
(ng #t)
(use "MonElim")
(use "RealConvLimToMon" (pt "xs") (pt "x"))
(use "CxsxM")
(use "p<=q")
;; ?^5:RCauchy xs([p]M(PosS p))
(use "RConvLimToRCauchy" (pt "x"))
;; 13-15
(use "RealConvLimElim1" (pt "x") (pt "M"))
(use "CxsxM")
;; 14
(use "RealConvLimElim2" (pt "xs") (pt "M"))
(use "CxsxM")
;; 15
(use "RealConvLimToRConvLim")
(use "CxsxM")
;; Proof finished.
;; (cp)
(save "RealConvLimToCauchy")

;; 2022-12-23.  We prove a variant of RealConvLimTimes where the limit
;; is not needed but instead bounds on the members of xs, ys.

;; RCauchyBdTimes
(set-goal "all xs,M,ys,N,p,q,K(
 all n Real(xs n) -> all n Real(ys n) ->
 RCauchy xs M -> RCauchy ys N ->
 Mon M -> Mon N ->
 all n abs(xs n)<<=2**p ->
 all n abs(ys n)<<=2**q ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RCauchy([n]xs n*ys n)K)")
(assume "xs" "M" "ys" "N" "p" "q" "K"
	"Rxs" "Rys" "xsConv" "ysConv" "MonM" "MonN" "xsBd" "ysBd" "KDef")
(intro 0)
(assume "r" "n" "m" "nBd" "mBd")
(ng #t)
;; ?^5:abs(xs n*ys n+ ~(xs m*ys m))<<=(1#2**r)
(simpreal (pf "xs n*ys n+ ~((xs m)*(ys m))===
               xs n*ys n+ ~(xs n*ys m)+(xs n*ys m)+ ~(xs m*ys m)"))
;; 6,7
(use "RealLeTrans"
     (pt "abs(xs n*ys n+ ~(xs n*ys m))+abs(xs n*ys m+ ~(xs m*ys m))"))
(simpreal "<-" "RealPlusAssoc")
(use "RealLeAbsPlus")
(autoreal)
;; ?^9:abs(xs n*ys n+ ~(xs n*ys m))+abs(xs n*ys m+ ~(xs m*ys m))<<=(1#2**r)
(use "RealLeTrans" (pt "RealPlus(1#2**PosS r)(1#2**PosS r)"))
(use "RealLeMonPlusTwo")
;; 18,19
(simpreal "<-" "RealTimesIdUMinus")
(simpreal "<-" "RealTimesPlusDistr")
;; ?^23:abs(xs n*(ys n+ ~(ys m)))<<=(1#2**PosS r)
(simpreal "RealAbsTimes")
;; ?^27:abs(xs n)*abs(ys n+ ~(ys m))<<=(1#2**PosS r)
(use "RealLeTrans" (pt "RealTimes(2**p)(1#2**(p+r+1))"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealLeZeroAbs")
(autoreal)
(use "xsBd")
;; ?^35:abs(ys n+ ~(ys m))<<=(1#2**(p+r+1))
(use "RCauchyElim" (pt "N"))
(use "ysConv")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB1")
(use "nBd")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB1")
(use "mBd")
;; ?^31:RealTimes(2**p)(1#2**(p+r+1))<<=(1#2**PosS r)
(use "RatLeToRealLe")
(ng #t)
(simp "PosExpTwoNatPlus")
(use "PosLeMonPosExp")
(simp "<-" "PosPlus2RewRule")
(simp "PosToNatPlus")
(use "NatLeMonPlus")
(use "Truth")
(use "Truth")
(autoreal)
;; ?^19:abs(xs n*ys m+ ~(xs m*ys m))<<=(1#2**PosS r)
(simpreal "<-" "RealTimesUMinusId")
(simpreal "<-" "RealTimesPlusDistrLeft")
;; ?^58:abs((xs n+ ~(xs m))*ys m)<<=(1#2**PosS r)
(simpreal "RealAbsTimes")
;; ?^62:abs(xs n+ ~(xs m))*abs(ys m)<<=(1#2**PosS r)
(use "RealLeTrans" (pt "RealTimes(1#2**(q+r+1))(2**q)"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealLeZeroAbs")
(autoreal)
;; ?^69:abs(xs n+ ~(xs m))<<=(1#2**(q+r+1))
(use "RCauchyElim" (pt "M"))
(use "xsConv")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB2")
(use "nBd")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB2")
(use "mBd")
;; ?^70:abs(ys m)<<=2**q
(use "ysBd")
;; ?^66:RealTimes(1#2**(q+r+1))(2**q)<<=(1#2**PosS r)
(use "RatLeToRealLe")
(ng #t)
(simp "PosExpTwoNatPlus")
(use "PosLeMonPosExp")
(simp "<-" "PosPlus2RewRule")
(simp "PosToNatPlus")
(use "NatLeMonPlus")
(use "Truth")
(use "Truth")
(autoreal)
;; ?^17:RealPlus(1#2**PosS r)(1#2**PosS r)<<=(1#2**r)
(simpreal "RealPlusHalfExpPosS")
(use "RealLeRefl")
(autoreal)
;; ?^7:xs n*ys n+ ~(xs m*ys m)===xs n*ys n+ ~(xs n*ys m)+xs n*ys m+ ~(xs m*ys m)
(use "RealPlusCompat")
(use "RealEqTrans" (pt "xs n*ys n+0"))
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(simpreal "RealPlusMinusZero")
(simpreal "RealPlusComm")
(simpreal "RealPlusMinusZero")
(use "RealEqRefl")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RCauchyBdTimes")

;; RealCauchyBdTimes
(set-goal "all xs,M,ys,N,p,q,K(
 RealCauchy xs M -> RealCauchy ys N ->
 all n abs(xs n)<<=2**p ->
 all n abs(ys n)<<=2**q ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RealCauchy([n]xs n*ys n)K)")
(assume "xs" "M" "ys" "N" "p" "q" "K"	"xsConv" "ysConv" "xsBd" "ysBd" "KDef")
(inst-with-to "RealCauchyToReals" (pt "xs") (pt "M") "xsConv" "Rxs")
(inst-with-to "RealCauchyToReals" (pt "ys") (pt "N") "ysConv" "Rys")
(inst-with-to "RealCauchyToMon" (pt "xs") (pt "M") "xsConv" "MonM")
(inst-with-to "RealCauchyToMon" (pt "ys") (pt "N") "ysConv" "MonN")
(inst-with-to "RealCauchyToRCauchy" (pt "xs") (pt "M") "xsConv" "RCxs")
(inst-with-to "RealCauchyToRCauchy" (pt "ys") (pt "N") "ysConv" "RCys")
(drop "xsConv" "ysConv")
(intro 0)
;; 16-18
(assume "n")
(autoreal)
;; ?^17:Mon K
(intro 0)
(assume "p0" "q0" "p0<=q0")
(simp "KDef")
(simp "KDef")
(use "NatLeMonMax")
(use "MonElim")
(use "MonN")
(use "p0<=q0")
(use "MonElim")
(use "MonM")
(use "p0<=q0")
;; ?^18:RCauchy([n]xs n*ys n)K
(use "RCauchyBdTimes" (pt "M") (pt "N") (pt "p") (pt "q"))
(auto)
;; Proof finished.
;; (cp)
(save "RealCauchyBdTimes")

;; 2022-12-24.
;; RCauchyPlusConvZero
(set-goal "all xs,M,zs,N,K(
 all n Real(xs n) ->
 all n Real(zs n) ->
 RCauchy xs M -> RConvLim zs 0 N ->
 all p K p=M(PosS p)max N(PosS(PosS p)) ->
 RCauchy([n]xs n+zs n)K)")
(assume "xs" "M" "zs" "N" "K" "Rxs" "Rzs" "CxsM" "Czs0N" "KDef")
(intro 0)
(assume "p" "n" "m" "nBd" "mBd")
(ng #t)
;; ?^5:abs(xs n+zs n+ ~(xs m+zs m))<<=(1#2**p)
(simpreal "RealUMinusPlus")
(simpreal (pf "xs n+zs n+(~(xs m)+ ~(zs m))===xs n+ ~(xs m)+zs n+  ~(zs m)"))
(use "RealLeTrans" (pt "abs(xs n+ ~(xs m)+zs n)+abs~(zs m)"))
(use "RealLeAbsPlus")
(autoreal)
(simpreal "RealAbsUMinus")
(use "RealLeTrans" (pt "abs(xs n+ ~(xs m))+abs(zs n)+abs(zs m)"))
(use "RealLeMonPlus")
(autoreal)
(use "RealLeAbsPlus")
(autoreal)
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusHalfExpPosS")
(use "RealLeMonPlusTwo")
;; 28,29
(use "RCauchyElim" (pt "M"))
(use "CxsM")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB1")
(use "nBd")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB1")
(use "mBd")
;; 29
(simpreal "<-" "RealPlusHalfExpPosS")
(use "RealLeMonPlusTwo")
;; 40,41
;; ?^40:abs(zs n)<<=(1#2**PosS(PosS p))
(simpreal "<-" (pf "zs n+ RealUMinus 0===zs n"))
(use "RConvLimElim" (pt "N"))
(use "Czs0N")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB2")
(use "nBd")
(ng #t)
(use "RealPlusZero")
(autoreal)
;; ?^41:abs(zs m)<<=(1#2**PosS(PosS p))
(simpreal "<-" (pf "zs m+ RealUMinus 0===zs m"))
(use "RConvLimElim" (pt "N"))
(use "Czs0N")
(use "NatLeTrans" (pt "K p"))
(simp "KDef")
(use "NatMaxUB2")
(use "mBd")
(ng #t)
(use "RealPlusZero")
(autoreal)
;; ?^10:xs n+zs n+(~(xs m)+ ~(zs m))===xs n+ ~(xs m)+zs n+ ~(zs m)
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RCauchyPlusConvZero")

;; RealCauchyPlusConvZero
(set-goal "all xs,M,zs,N,K(
 RealCauchy xs M -> RealConvLim zs 0 N ->
 all p K p=M(PosS p)max N(PosS(PosS p)) ->
 RealCauchy([n]xs n+zs n)K)")
(assume "xs" "M" "zs" "N" "K" "CxsM" "Czs0N" "KDef")
(inst-with-to "RealCauchyToReals" (pt "xs") (pt "M") "CxsM" "Rxs")
(inst-with-to
 "RealConvLimElim1"
 (pt "zs") (pt "RealConstr([n](0#1))([p]Zero)") (pt "N") "Czs0N" "Rzs")
(inst-with-to "RealCauchyToMon" (pt "xs") (pt "M") "CxsM" "MonM")
(inst-with-to
 "RealConvLimToMon"
 (pt "zs") (pt "RealConstr([n](0#1))([p]Zero)") (pt "N") "Czs0N" "MonN")
(inst-with-to "RealCauchyToRCauchy" (pt "xs") (pt "M") "CxsM" "xsConv")
(inst-with-to
 "RealConvLimToRConvLim"
 (pt "zs") (pt "RealConstr([n](0#1))([p]Zero)") (pt "N") "Czs0N" "zs0Conv")
(drop "CxsM" "Czs0N")
(intro 0)
(assume "n")
(autoreal)
;; ?^17:Mon K
(intro 0)
(assume "p" "q" "p<=q")
(simp "KDef")
(simp "KDef")
(use "NatLeMonMax")
(use "MonElim")
(use "MonM")
(use "p<=q")
(use "MonElim")
(use "MonN")
(use "p<=q")
;; ?^18:RCauchy([n]xs n+zs n)K
(use "RCauchyPlusConvZero" (pt "M") (pt "N"))
(auto)
;; Proof finished.
;; (cp)
(save "RealCauchyPlusConvZero")

;; As an example we prove that the geometric sequence converges to 0,
;; with an explicit modulus of convergence.

;; GeomSeqRealConvLimAux
(set-goal "all p,x,q,n(
     Real x ->
     RealPos(1+ ~(abs x))p -> PosPred(2**PosS p)*q<=n -> abs(x**n)<<=(1#2**q))")
(assume "p" "x" "q" "n" "Rx" "absx<1" "Mq<=n")
(use "RealLeTrans" (pt "RealExp(1+ RealUMinus(1#2**PosS p))n"))
;; 3,4
(simpreal "RealAbsExp")
(use "RealLeMonExpBase")
(use "RealLeZeroAbs")
(use "Rx")
(use "RealLePlusUMinusR")
(autoreal)
(use "RealPosToLe")
(autoreal)
(use "absx<1")
(use "Rx")
;; ?^4:(1+ ~(1#2**PosS p))**n<<=(1#2**q)
(use "RealLeCompat"
     (pt "RealConstr([m](1+ ~(1#2**(PosS p)))**n)([p]Zero)")
     (pt "RealConstr([n]1#2**q)([p]Zero)"))
;; 15-17
(use "RatExpRealExp")
(use "RealEqRefl")
(use "RealRat")
;; ?^17:(1+ ~(1#2**PosS p))**n<<=(1#2**q)
(use "RatLeToRealLe")
(ng #t)
;; ?^20:([if (2**PosS p=1) 0 (2**PosS p--1)]#2**PosS p)**n<=(1#2**q)
(simp "PosMinusOnePred")
;; ?^21:([if (2**PosS p=1) 0 (PosPred(2**PosS p))]#2**PosS p)**n<=(1#2**q)
(assert "2**(PosS p) = 1 -> F")
(assume "2**(p+1)=1")
(assert "2<=1")
(use "PosLeTrans" (pt "2**(PosS p)"))
(use "Truth")
(simp "2**(p+1)=1")
(use "Truth")
(assume "Absurd")
(use "Absurd")
(assume "2**(p+1)/=1")
(simp "2**(p+1)/=1")
(ng #t)
(use "RatLeUDivUDivInv")
(use "Truth")
;; ?^36:RatUDiv(1#2**q)<=RatUDiv((PosPred(2**PosS p)#2**PosS p)**n)
(simprat "RatUDivExp")
;; ?^37:RatUDiv(1#2**q)<=RatUDiv(PosPred(2**PosS p)#2**PosS p)**n
(ng #t)
;; ?^38:2**q<=(2**PosS p#PosPred(2**PosS p))**n
(assert "all p0 p0*(1#p0)==1")
(assume "p0")
(use "Truth")
(assume "RatTimesInv")
(simp
 "RatLeCompat"
 (pt "(1+PosToNat(PosPred(2**PosS p))*(1#(PosPred(2**PosS p))))**(PosToNat q)")
 (pt "(1+(1#(PosPred(2**PosS p))))**n"))
;; 43-45
;; ?^43:(1+PosPred(2**PosS p)*(1#PosPred(2**PosS p)))**q<=
;;      (1+(1#PosPred(2**PosS p)))**n
(use
 "RatLeTrans"
 (pt "((1+(1#(PosPred(2**PosS p))))**(PosToNat(PosPred(2**PosS p))))**
      (PosToNat q)"))
;; 46,47
;; ?^46:(1+PosPred(2**PosS p)*(1#PosPred(2**PosS p)))**q<=
;;      (1+(1#PosPred(2**PosS p)))**PosPred(2**PosS p)**q
(use "RatLeMonExpBase")
;; 48,49
(simp "PosToNatToIntId")
(simprat "RatTimesInv")
(use "Truth")
;; ?^49:1+PosPred(2**PosS p)*(1#PosPred(2**PosS p))<=
;;      (1+(1#PosPred(2**PosS p)))**PosPred(2**PosS p)
(use "RatLeExpBernoulli")
;; ?^52:~1<=(1#PosPred(2**PosS p))
(use "Truth")
;; ?^47:(1+(1#PosPred(2**PosS p)))**PosPred(2**PosS p)**q<=
;;      (1+(1#PosPred(2**PosS p)))**n
(simprat "<-" "RatExpNatTimes")
(simp "<-" "PosToNatTimes")
(use "RatLeMonExp")
(use "Truth")
(use "Mq<=n")
;; ?^45:(2**PosS p#PosPred(2**PosS p))**n==(1+(1#PosPred(2**PosS p)))**n
(use "RatExpCompat")
;; ?^57:(2**PosS p#PosPred(2**PosS p))==1+(1#PosPred(2**PosS p))
(use "RatEqvTimesCancelR" (pt "(PosPred(2**PosS p)#1)"))
;; 58,59
;; ?^58:0<abs(PosPred(2**PosS p))
(use "RatNotZeroToZeroLtAbs")
;; ?^60:PosPred(2**PosS p)==0 -> F
(ng #t)
(assume "Absurd")
(use "Absurd")
;; ?^59:(2**PosS p#PosPred(2**PosS p))*PosPred(2**PosS p)==
;;      (1+(1#PosPred(2**PosS p)))*PosPred(2**PosS p)
(simprat "RatTimesPlusDistrLeft")
(simprat (pf "all p (1#p)*p==1"))
(simprat "<-" (pf "all p,q p*(RatUDiv q)==(p#q)")) ;RatTimesUDiv
;; 66,67
;; ?^66:2**PosS p*RatUDiv(PosPred(2**PosS p))*PosPred(2**PosS p)==
;;      RatTimes 1(PosPred(2**PosS p))+1
(simp "<-" "RatTimesAssoc")
(simprat (pf "RatUDiv(PosPred(2**PosS p))*(PosPred(2**PosS p))==
              (PosPred(2**PosS p))*RatUDiv(PosPred(2**PosS p))"))
(simprat "RatTimesUDivR")
(ng #t)
;; ?^73:2**PosS p=PosS(PosPred(2**PosS p))
(simp "PosSPosPredId")
(use "Truth")
(use "Truth")
;; ?^72:0<abs(PosPred(2**PosS p))
(use "RatNotZeroToZeroLtAbs")
;; ?^76:PosPred(2**PosS p)==0 -> F
(ng #t)
(assume "Absurd")
(use "Absurd")
;; ?^70:RatUDiv(PosPred(2**PosS p))*PosPred(2**PosS p)==
;;      PosPred(2**PosS p)*RatUDiv(PosPred(2**PosS p))
(use "Truth")
;; ?^67:all p,q p*RatUDiv q==(p#q)
(strip)
(use "Truth")
;; ?^65:all p (1#p)*p==1
(strip)
(use "Truth")
;; ?^44:2**q==(1+PosPred(2**PosS p)*(1#PosPred(2**PosS p)))**q
(simp "PosToNatToIntId")
;; ?^81:2**q==(1+PosPred(2**PosS p)*(1#PosPred(2**PosS p)))**q
(simp "PosToNatToIntId")
;; ?^82:2**q==(1+PosPred(2**PosS p)*(1#PosPred(2**PosS p)))**q
(simp "RatTimes0CompRule")
(simp (pf "2**q=RatExp 2 q"))
(use "RatExpCompat")
(simp "PosTimes0RewRule")
(simp "IntTimes1RewRule")
(simp (pf "2=RatPlus 1 1"))
(use "RatPlusCompat")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; Proof finished
;; (cp)
(save "GeomSeqRealConvLimAux")

;; (pp "GeomSeqConv")

;; We show that convergence also holds in the sense that we can prove
;; RealConvLim([n]x**n)0([q]PosPred(2**PosS p)*q)

;; GeomSeqRealConvLim
(set-goal "all x,p,M(
 Real x -> 
 RealPos(1+ ~abs x)p ->
 all q M q=PosToNat(PosPred(2**PosS p)*q) ->
 RealConvLim([n]x**n)0 M)")
(assume "x" "p" "M" "Rx" "absx<1" "MDef")
(intro 0)
;; 3-6
(ng #t)
(assume "n")
(autoreal)
;; ?^5:Mon M
(intro 0)
(assume "p1" "q" "p1<=q")
(simp "MDef")
(simp "MDef")
(simp "PosToNatLe")
(use "p1<=q")
;; ?^6:RConvLim([n]x**n)0 M
(intro 0)
(assume "q" "n")
(simp "MDef")
(assume "nBd")
(ng #t)
(simpreal "RealPlusZero")
(use "GeomSeqRealConvLimAux" (pt "p"))
(use "Rx")
(use "absx<1")
(use "nBd")
(autoreal)
;; Proof finished.
;; (cp)
(save "GeomSeqRealConvLim")

;; 2.  Sum
;; =======

;; Theorems in 2.  Sum
;; RealIfReal
;; RealIfCompat
;; RealAbsIf
;; RealPlusIf
;; RealUMinusIf
;; RealTimesIf
;; RealIfImpToLe
;; RealLeMonIf
;; RealPlusIfNatLtLe
;; RSum
;; RSumExFree
;; RealSumReal
;; RealSumZeroSucc
;; RealLeMonSum
;; RealSumCompat
;; RealSumShiftUp
;; RealSumShiftDown
;; RealSumShiftUpMinus
;; RealSumZeroShiftUp
;; RealTimesSumDistr
;; RealTimesSumDistrLeft
;; RealSumSplit
;; RealSumZeroSplit
;; RealSumZeroSplitMod
;; RealSumMinus
;; RealSumZeroMinus
;; RealSumZeroMinusMod
;; RealSumOne
;; RealSumSplitL
;; RealSumPlus
;; RealSumUMinus
;; RealLeAbsSum
;; RealSumZeros
;; RealSumZerosSharp
;; RealIfImpToIfIf
;; RealSumSplitTwo
;; RatSumRealSum
;; RealGeomSumEqvNoDivAux1
;; RealGeomSumEqvNoDivOneHalf

;; 2023-01-24.  For conditional sums we need properties of if-terms
;; with  a boolean test and real alternatives.

;; RealIfReal (was RealIfBooleReal)
(set-goal "all boole,x,y(Real x -> Real y -> Real[if boole x y])")
(cases)
(auto)
;; Proof finished.
;; (cp)
(save "RealIfReal")

;; RealIfCompat (was RealIfBooleCompat)
(set-goal
 "all boole,x,x0,y,y0(x===x0 -> y===y0 -> [if boole x y]===[if boole x0 y0])")
(cases)
(auto)
;; Proof finished.
;; (cp)
(save "RealIfCompat")

;; RealIfCompatFull
(set-goal
 "all boole,boole0,x,x0,y,y0(boole=boole0 -> x===x0 -> y===y0 ->
 [if boole x y]===[if boole0 x0 y0])")
(cases)
;; 2,3
(cases)
;; 4,5
(ng #t)
(search)
;; 5
(assume "x" "x0" "y" "y0" "Absurd")
(ng "Absurd")
(efproof)
;; 3
(cases)
;; 9,10
(assume "x" "x0" "y" "y0" "Absurd")
(ng "Absurd")
(efproof)
;; 10
(ng #t)
(search)
;; Proof finished.
;; (cp)
(save "RealIfCompatFull")

;; RealAbsIf (was RealIfBooleAbs)
(set-goal "all boole,x,y(Real x -> Real y ->
 abs[if boole x y]===[if boole (abs x) (abs y)])")
(cases)
;; 2,3
(assume "x" "y" "Rx" "Ry")
(use "RealEqRefl")
(autoreal)
;; 3
(assume "x" "y" "Rx" "Ry")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealAbsIf")

;; RealPlusIf
(set-goal "all x,y,x0,y0(Real x -> Real y -> Real x0 -> Real y0 ->
 all boole [if boole x y]+[if boole x0 y0]===[if boole (x+x0) (y+y0)])")
(assume "x" "y" "x0" "y0" "Rx" "Ry" "Rx0" "Ry0")
(cases)
(ng #t)
(use "RealEqRefl")
(autoreal)
(ng #t)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealPlusIf")

;;  RealUMinusIf
(set-goal "all x,y(Real x -> Real y ->
 all boole ~[if boole x y]===[if boole (~x) (~y)])")
(assume "x" "y" "Rx" "Ry")
(cases)
(use "RealEqRefl")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealUMinusIf")

;; RealTimesIf
(set-goal "all x,y,x0,y0(Real x -> Real y -> Real x0 -> Real y0 ->
 all boole [if boole x y]*[if boole x0 y0]===[if boole (x*x0) (y*y0)])")
(assume "x" "y" "x0" "y0" "Rx" "Ry" "Rx0" "Ry0")
(cases)
(ng #t)
(use "RealEqRefl")
(autoreal)
(ng #t)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealTimesIf")

;; RealIfImpToLe (was RealIfBooleImpToLe)
(set-goal "all x(
 0<<=x -> 
 all boole,boole0(
  (boole -> boole0) -> [if boole x 0]<<=[if boole0 x 0]))")
(assume "x" "0<=x")
(cases)
(cases)
(assume "Useless")
(use "RealLeRefl")
(autoreal)
;; 6
(assume "Absurd")
(use "EfRealLe")
(use "Absurd")
(use "Truth")
;; 4
(cases)
(assume "Useless")
(ng #t)
(use "0<=x")
(assume "Useless")
(use "RatLeToRealLe")
(use "Truth")
;; Proof finshed.
;; (cp)
(save "RealIfImpToLe")

;; RealLeMonIf
(set-goal "all x,y,x0,y0(Real x -> Real y -> Real x0 -> Real y0 ->
 all boole((boole -> x<<=x0) -> (negb boole -> y<<=y0) ->
 [if boole x y]<<=[if boole x0 y0]))")
(assume "x" "y" "x0" "y0" "Rx" "Ry" "Rx0" "Ry0")
(cases)
(ng #t)
(assume "THyp" "Useless")
(use "THyp")
(use "Truth")
(assume "Useless" "FHyp")
(use "FHyp")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealLeMonIf")

;; RealPlusIfNatLtLe
(set-goal "all n,m,x(Real x ->  [if (m<n) x 0]+[if (n<=m) x 0]===x)")
(assume "n" "m" "x" "Rx")
(use "NatLeLtCases" (pt "n") (pt "m"))
;; 3,4
(assume "n<=m")
(simp "n<=m")
(ng #t)
(simp (pf "m<n -> F"))
(ng #t)
(use "RealZeroPlus")
(use "Rx")
(assume "m<n")
(assert "n<n")
(use "NatLeLtTrans" (pt "m"))
(use "n<=m")
(use "m<n")
(assume "Absurd")
(use "Absurd")
;; 4
(assume "m<n")
(simp "m<n")
(ng #t)
(simp (pf "n<=m -> F"))
(ng #t)
(use "RealPlusZero")
(use "Rx")
(assume "n<=m")
(assert "n<n")
(use "NatLeLtTrans" (pt "m"))
(use "n<=m")
(use "m<n")
(assume "Absurd")
(use "Absurd")
;; Proof finshed.
;; (cp)
(save "RealPlusIfNatLtLe")

;; RealPlusIfNatLeLt
(set-goal "all n,m,x(Real x ->  [if (m<=n) x 0]+[if (n<m) x 0]===x)")
(assume "n" "m" "x" "Rx")
(use "NatLeLtCases" (pt "m") (pt "n"))
;; 3,4
(assume "m<=n")
(simp "m<=n")
(ng #t)
(simp (pf "n<m -> F"))
(ng #t)
(use "RealPlusZero")
(use "Rx")
(assume "n<m")
(assert "n<n")
(use "NatLtLeTrans" (pt "m"))
(use "n<m")
(use "m<=n")
(assume "Absurd")
(use "Absurd")
;; 4
(assume "n<m")
(simp "n<m")
(ng #t)
(simp (pf "m<=n -> F"))
(ng #t)
(use "RealZeroPlus")
(use "Rx")
(assume "m<=n")
(assert "n<n")
(use "NatLtLeTrans" (pt "m"))
(use "n<m")
(use "m<=n")
(assume "Absurd")
(use "Absurd")
;; Proof finshed.
;; (cp)
(save "RealPlusIfNatLeLt")

(add-program-constant "RealSum" (py "nat=>nat=>(nat=>rea)=>rea"))

;; (add-var-name "xs" "ys" (py "nat=>rea"))

(add-computation-rules
 "RealSum n Zero xs" "0"
 "RealSum n(Succ m)xs" "RealSum n m xs+xs(n+m)")

;; The number m in (RealSum n m xs) says how many elements starting with (xs n)
;; are summed up

(set-totality-goal "RealSum")
(assert "all xs,n,m TotalRea(RealSum n m xs)")
(assume "xs" "n")
(ind)
;; 5,6
(ng #t)
(use "TotalVar")
;; 6
(assume "m" "IH")
(ng #t)
(use "RealPlusTotal")
(use "IH")
(use "TotalVar")
;; Assertion proved.
(assume "Assertion")
(fold-alltotal)
(assume "n")
(fold-alltotal)
(assume "m")
(fold-alltotal)
(assume "xs")
(use "Assertion")
;; Proof finished.
;; (cp)
(save-totality)

;; Problem: RealSum Zero(Succ n)xs is not normal.  Solution: cRSum

;; RSum
(set-goal "all n,m,xs exl x x eqd RealSum n m xs")
(assume "n" "m" "xs")
(intro 0 (pt "RealSum n m xs"))
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "RSum")

(animate "RSum")

;; RSumExFree
(set-goal "all n,m,xs cRSum n m xs eqd RealSum n m xs")
(assume "n" "m" "xs")
(ng #t)
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "RSumExFree")

(deanimate "RSum")

(set-totality-goal "cRSum")
(fold-alltotal)
(assume "n")
(fold-alltotal)
(assume "m")
(fold-alltotal)
(assume "xs")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use the deanimated cRSum instead of RealSum.

;; RealSumReal
(set-goal "all xs(all n Real(xs n) ->  all n,m Real(RealSum n m xs))")
(assume "xs" "Rxs")
(assert "all m,n Real(RealSum n m xs)")
(ind)
;; 5,6
(assume "n")
(ng #t)
(use "RealRat")
;; 6
(assume "m" "IH")
(ng #t)
(assume "n")
(use "RealPlusReal")
(use "IH")
(use "Rxs")
;; Assertion proved.
;; 3
(assume "Assertion" "n" "m")
(use "Assertion")
;; Proof finished.
;; (cp)
(save "RealSumReal")

;; cRSumReal
(set-goal "all xs(all n Real(xs n) -> all n,m Real(cRSum n m xs))")
(assume "xs" "Rxs" "n" "m")
(simp "RSumExFree")
(use "RealSumReal")
(use "Rxs")
;; Proof finished.
;; (cp)
(save "cRSumReal")

;; 2023-03-27.  RealSumZeroSucc added.  This a special case of
;; RealSum1CompRule with (xs n) instead of (Zero+xs n)

;; RealSumZeroSucc
(set-goal "all m,xs(all n Real(xs n) ->
 RealSum Zero(Succ m)xs===RealSum Zero m xs+xs m)")
(assume "n" "xs" "Rxs")
(ng #t)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumZeroSucc")

;; RealLeMonSum
(set-goal "all xs,ys,m,n(all l(n<=l -> l<n+m -> xs l<<=ys l) ->
 RealSum n m xs<<=RealSum n m ys)")
(assume "xs" "ys")
(ind)
;; 3,4
(assume "n" "Useless")
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
;; 4
(assume "m" "IH" "n" "LeHyp")
(ng #t)
(use "RealLeMonPlusTwo")
(use "IH")
(assume "l" "n<=l" "l<n+m")
(use "LeHyp")
(use "n<=l")
(use "NatLtTrans" (pt "n+m"))
(use "l<n+m")
(use "Truth")
;; ?^11:xs(n+m)<<=ys(n+m)
(use "LeHyp")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealLeMonSum")

;; RealSumCompat
(set-goal "all xs,ys,n,m(all l(n<=l -> l<n+m -> xs l===ys l) ->
 RealSum n m xs===RealSum n m ys)")
(assume "xs" "ys" "n" "m" "xs=ys")
(use "RealLeAntiSym")
;; 3,4
(use "RealLeMonSum")
(assume "l" "n<=l" "l<n+m")
(use "RealEqElim0")
(search)
;; 4
(use "RealLeMonSum")
(assume "l" "n<=l" "l<n+m")
(use "RealEqElim1")
(search)
;; Proof finished.
;; (cp)
(save "RealSumCompat")

;; RealSumShiftUp
(set-goal "all xs,l,n(
 all n Real(xs n) -> all m RealSum n m([n0]xs(l+n0))===RealSum(l+n)m xs)")
(assume "xs" "l" "n" "Rxs")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(use "RealPlusCompat")
(use "IH")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumShiftUp")

;; RealSumShiftDown
(set-goal "all xs,l,n(all n Real(xs n) -> l<=n ->
 all m RealSum n m xs===RealSum(n--l)m([n0]xs(l+n0)))")
(assume "xs" "l" "n" "Rxs" "l<=n")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(use "RealPlusCompat")
;; 9,10
(use "IH")
;; ?^10:xs(n+m)===xs(l+(n--l)+m)
(simp (pf "l+(n--l)=n"))
(use "RealEqRefl")
(autoreal)
(simp "NatPlusComm")
(use "NatMinusPlusEq")
(use "l<=n")
;; Proof finished.
;; (cp)
(save "RealSumShiftDown")

;; For RealSumTimes we will need a variant of RealSumShiftUp

;; RealSumShiftUpMinus
(set-goal "all xs,l,n(
 all n0 Real(xs n0) -> all m RealSum n m xs===RealSum(n+l)m([n0]xs(n0--l)))")
(assume "xs" "l" "n" "Rxs")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(use "RealPlusCompat")
(use "IH")
(simp (pf "n+l+m--l=n+m"))
(use "RealEqRefl")
(autoreal)
(simp "<-" "NatPlusAssoc")
(simp (pf "l+m=m+l"))
(use "Truth")
(use "NatPlusComm")
;; Proof finished.
;; (cp)
(save "RealSumShiftUpMinus")

;; 2023-04-20

;; RealSumZeroShiftUp
(set-goal "all xs,n(all n Real(xs n) -> all m
 RealSum Zero m xs===RealSum n m([l](xs(l--n))))")
(assume "xs" "n" "Rxs")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "IH")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumZeroShiftUp")

;; RealTimesSumDistr
(set-goal "all x,xs(Real x -> all n Real(xs n) -> all n,m(
 x*RealSum n m xs===RealSum n m([l]x*xs l)))")
(assume "x" "xs" "Rx" "Rxs" "n")
(ind)
;; 3,4
(ng #t)
(use "RealTimesZero")
(use "Rx")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "RealTimesPlusDistr")
(use "RealPlusCompat")
(use "IH")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealTimesSumDistr")

;; RealTimesSumDistrLeft
(set-goal "all x,xs(Real x -> all n Real(xs n) -> all n,m(
 (RealSum n m xs)*x===RealSum n m([l]xs l*x)))")
(assume "x" "xs" "Rx" "Rxs" "n" "m")
(use "RealEqTrans" (pt "RealSum n m([l0]x*xs l0)"))
;; 3,4
(simpreal "RealTimesComm")
(use "RealTimesSumDistr")
(auto)
(autoreal)
;; 4
(use "RealSumCompat")
(assume "l" "Useless1" "Useless2")
(ng #t)
(use "RealTimesComm")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealTimesSumDistrLeft")

;; Parallel to NatLubSplit we prove

;; RealSumSplit (was RealSumPlus)
(set-goal "all xs(all n Real(xs n) ->
 all n,m,l(RealSum n m xs+RealSum(n+m)l xs===RealSum n(m+l)xs))")
(assume "xs" "Rxs" "n" "m")
(ind)
;; 3,4
(ng #t)
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
;; 4
(assume "l" "IH")
(ng #t)
(simpreal "RealPlusAssoc")
(simpreal "IH")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumSplit")

;; 2023-03-27.  RealSumZeroSplit added as a special case of RealSumSplit
;; RealSumZeroSplit with n:=Zero and m instead of Zero+m

;; RealSumZeroSplit
(set-goal "all xs(all n Real(xs n) ->
 all m,l(RealSum Zero m xs+RealSum m l xs===RealSum Zero(m+l)xs))")
(assume "xs" "Rxs" "m" "l")
(simpreal (pf "RealSum m l xs===RealSum(Zero+m)l xs"))
(use "RealSumSplit")
(use "Rxs")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumZeroSplit")

;; RealSumZeroSplitMod
(set-goal "all xs(all n Real(xs n) ->
 all m,n(m<=n -> RealSum Zero m xs+RealSum m(n--m)xs===RealSum Zero n xs))")
(assume "xs" "Rxs" "m" "n" "m<=n")
(simpreal "RealSumZeroSplit")
(simp "NatPlusComm")
(simp "NatMinusPlusEq")
(use "RealEqRefl")
(autoreal)
(use "m<=n")
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RealSumZeroSplitMod")

;; RealSumMinus (close to RealSumSplit)
(set-goal "all xs(all n Real(xs n) -> all n,m,l(
 RealSum n(m+l)xs+ ~(RealSum n m xs)===RealSum(n+m)l xs))")
(assume "xs" "Rxs" "n" "m" "l")
(use "RealEqPlusCancelL" (pt "RealSum n m xs"))
(autoreal)
(simpreal "RealSumSplit")
(simpreal "RealPlusComm")
(simpreal "<-" "RealPlusAssoc")
(use "RealEqTrans" (pt "RealSum n(m+l)xs+0"))
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(simpreal "RealPlusComm")
(use "RealPlusMinusZero")
(autoreal)
;; 17
(use "RealPlusZero")
(autoreal)
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RealSumMinus")

;; RealSumZeroMinus
(set-goal "all xs(all n Real(xs n) -> all m,l(
 RealSum Zero(m+l)xs+ ~(RealSum Zero m xs)===RealSum m l xs))")
(assume "xs" "Rxs" "m" "l")
(simpreal (pf "RealSum m l xs===RealSum(Zero+m)l xs"))
(use "RealSumMinus")
(use "Rxs")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumZeroMinus")

;; RealSumZeroMinusMod
(set-goal "all xs(all n Real(xs n) -> all m,n(m<=n ->
 RealSum Zero n xs+ ~(RealSum Zero m xs)===RealSum m(n--m)xs))")
(assume "xs" "Rxs" "m" "n" "m<=n")
(use "RealEqvPlusCancelR" (pt "(RealSum Zero m xs)"))
(autoreal)
(simpreal "RealEqvPlusMinus")
(simpreal "RealPlusComm")
(simpreal "RealSumZeroSplitMod")
(use "RealEqRefl")
(autoreal)
(use "m<=n")
(use "Rxs")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumZeroMinusMod")

;; RealSumOne
(set-goal "all xs,n(Real(xs n) -> RealSum n(Succ Zero)xs===xs n)")
(assume "xs" "n" "Rxsn")
(ng #t)
(use "RealZeroPlus")
(use "Rxsn")
;; Proof finished.
;; (cp)
(save "RealSumOne")

;; Special case of RealSumSplit where the left sum has one element only.

;; RealSumSplitL (was RealSumPlusL)
(set-goal "all xs(all n Real(xs n) ->
 all n,m(RealSum n(Succ Zero)xs+RealSum(Succ n)m xs===RealSum n(Succ m)xs))")
(assume "xs" "Rxs" "n" "m")
(ng #t)
(inst-with-to "RealSumSplit" (pt "xs") "Rxs" (pt "n") (pt "Succ Zero") "Inst")
(ng "Inst")
(use "Inst")
;; Proof finished.
;; (cp)
(save "RealSumSplitL")

;; RealSumSucc takes care of the case where the right sum has one
;; element only.

;; RealSumPlus (was RealSumPlusSeq)
(set-goal "all xs,ys(all n Real(xs n) -> all n Real(ys n) -> all m,n(
 RealSum n m xs+RealSum n m ys===RealSum n m([l]xs l+ys l)))")
(assume "xs" "ys" "Rxs" "Rys")
(ind)
;; 3,4
(assume "n")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH" "n")
(ng #t)
(simpreal "<-" "IH")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal (pf "xs(n+m)+RealSum n m ys===(RealSum n m ys)+xs(n+m)"))
(simpreal "RealPlusAssoc")
(use "RealEqRefl")
(autoreal)
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumPlus")

;; RealSumUMinus
(set-goal "all xs(all n Real(xs n) -> all n,m(
 ~(RealSum n m xs)===RealSum n m([l]~(xs l))))")
(assume "xs" "Rxs" "n")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "<-" "IH")
(use "RealUMinusPlus")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumUMinus")

;; RealLeAbsSum
(set-goal "all xs(all n Real(xs n) -> all n,m(
  abs(RealSum n m xs)<<=RealSum n m([l]abs(xs l))))")
(assume "xs" "Rxs" "n")
(ind)
;; 3,4
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(use "RealLeTrans" (pt "abs(RealSum n m xs)+abs(xs(n+m))"))
(use "RealLeAbsPlus")
(autoreal)
(use "RealLeMonPlus")
(autoreal)
(use "IH")
;; Proof finished.
;; (cp)
(save "RealLeAbsSum")

;; RealSumZeros
(set-goal "all xs(all n xs n===0 -> all n,m RealSum n m xs===0)")
(assume "xs" "xsProp" "n")
(ind)
;; 3,4
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "xsProp")
(simpreal "IH")
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealSumZeros")

;; RealSumZerosSharp
(set-goal "all xs(all n Real(xs n) ->
 all n,m((all l(n<=l -> l<n+m -> xs l===0)-> RealSum n m xs===0)))")
(assume "xs" "Rxs" "n")
(ind)
;; 3,4
(assume "Useless")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH" "xsProp")
(ng #t)
(simpreal "IH")
(simpreal "RealZeroPlus")
(use "xsProp")
(use "Truth")
(ng #t)
(use "Truth")
(use "Rxs")
;; ?^11:all l(n<=l -> l<n+m -> xs l===0)
(assume "l" "n<=l" "l<n+m")
(use "xsProp")
(use "n<=l")
(use "NatLtTrans" (pt "n+m"))
(use "l<n+m")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealSumZerosSharp")

;; RealIfImpToIfIf (was RealIfBooleImpToIfIf)
(set-goal "all x(Real x -> all boole, boole0((boole -> boole0) ->
 [if boole0 [if boole x 0] 0]===[if boole x 0]))")
(assume "x" "Rx")
(cases)
;; 3,4
(cases)
;; 5,6
(assume "Useless")
(ng #t)
(use "RealEqRefl")
(use "Rx")
;; 6
(assume "Absurd")
(use "EfRealEq")
(use "Absurd")
(use "Truth")
;; 4
(ng #t)
(assume "boole" "Useless")
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealIfImpToIfIf")

;; 2023-03-15

;; (display-pconst "RealSum")
;; RealSum
;;   comprules
;; 0	RealSum n Zero xs	0
;; 1	RealSum n(Succ m)xs	RealSum n m xs+xs(n+m)

;; In nat.scm we had (add-var-name "ps" (py "nat=>boole"))
(add-var-name "qs" "rs" (py "nat=>boole"))

;; RealSumSplitTwo
(set-goal "all xs,ps(
     all n Real(xs n) -> 
     all n,m 
      RealSum n m xs===
      RealSum n m([l][if (ps l) (xs l) 0])+
      RealSum n m([l][if (ps l) 0 (xs l)]))")
(assume "xs" "ps" "Rxs" "n")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "IH")
(cases (pt "ps(n+m)"))
;; 10,11
(ng #t)
(assume "ps(n+m)")
(simpreal "RealPlusZero")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(simpreal (pf "(RealSum n m([n0][if (ps n0) 0 (xs n0)])+xs(n+m))===
               xs(n+m)+(RealSum n m([n0][if (ps n0) 0 (xs n0)]))"))
(use "RealEqRefl")
(autoreal)
(use "RealPlusComm")
(autoreal)
;; 11
(ng #t)
(assume "ps(n+m) -> F")
(simpreal "RealPlusZero")
(simpreal "RealPlusAssoc")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumSplitTwo")

;; 2023-04-19.  Another inclusion property, for RealSum

;; RatSumRealSum
(set-goal "all as,n,m RatSum n m as===RealSum n m as")
(assume "as" "n")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "RatPlusRealPlus")
(use "RealPlusCompat")
(use "IH")
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatSumRealSum")

;; 2023-04-16

;; We transfer theorems on RatGeomSum to RealGeomSum, using inclusion
;; properties

;; (search-about "RatGeomSum")

;; RatGeomSumEqvNoDivOneHalf
;; all n (1#2)*RatSum Zero n([n43741](1#2)**n43741)==1+ ~((1#2)**n)

;; RatGeomSumEqvNoDiv
;; all a,n (1+ ~a)*RatSum Zero n([n43676]a**n43676)==1+ ~(a**n)

;; It is unclear how a transformation of rat-propositions into
;; real-propositions should work.  Postponed.  We only have

;; RealGeomSumEqvNoDivAux1
(set-goal "all a,n,m
 (1+ ~a)*RatSum n m(RatExp a)===(RatExp a n)*(1+ ~(RatExp a m))")
(assume "a" "n" "m")
(use "RatEqvToRealEq")
(use "RatGeomSumEqvNoDiv")
;; Proof finished.
;; (cp)
(save "RealGeomSumEqvNoDivAux1")

;; RealGeomSumEqvNoDivOneHalf
(set-goal
 "all n,m (1#2)*RealSum n m([n](1#2)**n)===(1#2)**n*(1+ RealUMinus((1#2)**m))")
(assume "n" "m")
(simpreal (pf "RealSum n m([n](1#2)**n)===RatSum n m([n](1#2)**n)"))
(get 4)
(simpreal "RatSumRealSum")
(use "RealSumCompat")
(bpe-ng #t)
(assume "l" "Useless1" "Useless2")
(use "RatEqvToRealEq")
(use "Truth")
;; 3
(simpreal "<-" "RatTimesRealTimes")
;; ?^10:(1#2)*RatSum n m([n0](1#2)**n0)===(1#2)**n*(1+ ~((1#2)**m))
;; lhs ok
(simpreal "<-" "RatUMinusRealUMinus")
(simpreal "<-" "RatPlusRealPlus")
(simpreal "<-" "RatTimesRealTimes")
(use "RatEqvToRealEq")
(use "RatGeomSumEqvNoDivOneHalf")
;; Proof finished.
;; (cp)
(save "RealGeomSumEqvNoDivOneHalf")

;; 3.  Series
;; ==========

;; Theorems in 3.  Series
;; RSerConvLimElim
;; RealSerConvLimToReals
;; RealSerConvLimToReal
;; RealSerConvLimToMon
;; RealSerConvLimToRSerConvLim
;; RealSerConvToReals
;; RealSerConvToMon
;; RealSerConvToRSerConv
;; RSerAbsConvToConv, RealSerAbsConvToConv
;; GeomSumEq
;; RConvLimShiftStrengthened, RealConvLimShiftStrengthened
;; GeomSerRealConvLimAuxStrengthened
;; GeomSerRealConvLimStrengthened
;; GeomSerRealCauchyStrengthened

(add-ids
 (list (list "RSerConvLim"
	     (make-arity (py "nat=>rea") (py "rea") (py "pos=>nat"))))
 '("all xs,x,M(all p,n(M p<=n -> abs(cRSum Zero(Succ n)xs+ ~x)<<=(1#2**p)) ->
               RSerConvLim xs x M)"
   "RSerConvLimIntro"))

;; RSerConvLimElim
(set-goal "all xs,x,M(
     RSerConvLim xs x M -> 
     all p,n(M p<=n -> abs(cRSum Zero(Succ n)xs+ ~x)<<=(1#2**p)))")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RSerConvLimElim")

(add-ids
 (list (list "RealSerConvLim"
	     (make-arity (py "nat=>rea") (py "rea") (py "pos=>nat"))))
 '("all xs,x,M(all n Real(xs n) -> Real x -> Mon M -> RSerConvLim xs x M ->
               RealSerConvLim xs x M)" "RealSerConvLimIntro"))

;; RealSerConvLimToReals
(set-goal "all xs,x,M(RealSerConvLim xs x M -> all n Real(xs n))")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvLimToReals")

;; RealSerConvLimToReal
(set-goal "all xs,x,M(RealSerConvLim xs x M -> Real x)")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvLimToReal")

;; RealSerConvLimToMon
(set-goal "all xs,x,M(RealSerConvLim xs x M -> Mon M)")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvLimToMon")

;; RealSerConvLimToRSerConvLim
(set-goal "all xs,x,M(RealSerConvLim xs x M -> RSerConvLim xs x M)")
(assume "xs" "x" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvLimToRSerConvLim")

;; 2023-01-06.  New definition of RSerConv with n rather than Succ n.
;; Redone until GeomSerRealCauchy (end of 4.  Series)

;; 2023-03-26.  Definition of RSerConv adapted to the new definition
;; of (RealSum n m xs) where m is the length of the sum.

(add-ids
 (list (list "RSerConv" (make-arity (py "nat=>rea") (py "pos=>nat"))))
 '("all xs,M(all p,n,m(M p<=n -> abs(RealSum n m xs)<<=(1#2**p)) ->
    RSerConv xs M)" "RSerConvIntro"))

;; RSerConvElim
(set-goal "all xs,M(
     RSerConv xs M -> 
     all p,n,m(M p<=n -> abs(RealSum n m xs)<<=(1#2**p)))")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RSerConvElim")

(add-ids
 (list (list "RealSerConv" (make-arity (py "nat=>rea") (py "pos=>nat"))))
 '("all xs,M(
   all n Real(xs n) -> Mon M -> RSerConv xs M -> RealSerConv xs M)"
   "RealSerConvIntro"))

;; RealSerConvToReals 
(set-goal "all xs,M(RealSerConv xs M -> all n Real(xs n))")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvToReals")

;; RealSerConvToMon
(set-goal "all xs,M(RealSerConv xs M -> Mon M)")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvToMon")

;; RealSerConvToRSerConv
(set-goal "all xs,M(RealSerConv xs M -> RSerConv xs M)")
(assume "xs" "M")
(elim)
(search)
;; Proof finished.
;; (cp)
(save "RealSerConvToRSerConv")

;; 2023-05-12.
;; RSerAbsConvToConv
(set-goal "all xs,M(all n Real(xs n) ->
 RSerConv([n]abs(xs n))M -> RSerConv xs M)")
(assume "xs" "M" "Rxs" "CAbs")
(intro 0)
(assume "p" "n" "m" "nBd")
(use "RealLeTrans" (pt "abs(RealSum n m([l]abs(xs l)))"))
(use "RealLeTrans" (pt "RealSum n m([l]abs(xs l))"))
(use "RealLeAbsSum")
(use "Rxs")
(use "RealLeIdAbs")
(autoreal)
(use "RSerConvElim" (pt "M"))
(use "CAbs")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RSerAbsConvToConv")

;; RealSerAbsConvToConv
(set-goal "all xs,M(all n Real(xs n) ->
 RealSerConv([n]abs(xs n))M -> RealSerConv xs M)")
(assume "xs" "M" "Rxs" "CAbs")
(intro 0)
;; 3-5
(use "Rxs")
;; 4
(use "RealSerConvToMon" (pt "[n]abs(xs n)"))
(use "CAbs")
;; 5
(use "RSerAbsConvToConv")
(use "Rxs")
(use "RealSerConvToRSerConv")
(use "CAbs")
;; Proof finished.
;; (cp)
(save "RealSerAbsConvToConv")

;; GeomSumEq
(set-goal "all x,p(
     Real x -> 
     RealPos abs(1+ ~x)p -> 
     all n RealSum Zero n(RealExp x)===(1+ ~(x**n))*RealUDiv(1+ ~x)p)")
(assume "x" "p" "Rx" "x/=1" "n0")
(ind (pt "n0"))
;; 3,4
(ng #t)
(simpreal "RealZeroTimes")
(use "RatEqvToRealEq")
(use "Truth")
(autoreal)
;; 4
(assume "n" "IH")
(assert "Real(RealUDiv(1+ ~x)p)")
(use "RealUDivReal")
(realproof)
(use "x/=1")
;; Assertion proved.
(assume "Real1/(1-x)")
(ng #t)
(use "RealEqTrans" (pt "(1+ ~(x**n))*(RealUDiv(1+ ~x) p)+x**n"))
;; 16,17
(use "RealPlusCompat")
(use "IH")
(use "RealEqRefl")
(realproof)
;; 17
(use "RealEqTrans"
     (pt "(1+ ~(x**n))*(RealUDiv(1+ ~x) p)+
          (x**n+ ~(x**(Succ n)))*(RealUDiv(1+ ~x) p)"))
;; 21,22
(use "RealPlusCompat")
(use "RealEqRefl")
(realproof)
(use "RealEqTrans" (pt "x**n*1"))
(use "RealEqSym")
(use "RealTimesOne")
(realproof)
(use "RealEqTrans" (pt "x**n*((1+ ~x)*(RealUDiv(1+ ~x) p))"))
;; 30,31
(simpreal "RealTimesUDivR2")
(simpreal "RealTimesOne")
(use "RealEqRefl")
(autoreal)
(use "x/=1")
(autoreal)
;; ?^31:x**n*((1+ ~x)*RealUDiv(1+ ~x)p)===(x**n+ ~(x**Succ n))*RealUDiv(1+ ~x)p
(simpreal "RealTimesAssoc")
(use "RealTimesCompat")
;; 42,43
(simpreal "RealTimesPlusDistr")
(simpreal "RealTimesOne")
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(ng #t)
(use "RealTimesIdUMinus")
(autoreal)
;; ?^43:RealUDiv(1+ ~x)p===RealUDiv(1+ ~x)p
(use "RealEqRefl")
(autoreal)
;; 22
(simpreal "<-" "RealTimesPlusDistrLeft")
(use "RealTimesCompat")
;; 61,62
(ng #t)
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal (pf "~(x**n)+x**n=== x**n+ ~(x**n)"))
(simpreal "RealPlusMinusZero")
(use "RatEqvToRealEq")
(use "Truth")
(autoreal)
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "GeomSumEq")

;; 2023-03-12.  We strengthen RConvLimShift by weakening its premise
;; M0 p=Pred(M p) to Pred(M p)<=M0 p

;; RConvLimShiftStrengthened
(set-goal "all xs,y,M,M0(all p Pred(M p)<=M0 p ->
 RConvLim xs y M -> RConvLim([n]xs(Succ n))y M0)")
(assume "xs" "y" "M" "M0" "M0Prop" "MProp")
(intro 0)
(ng #t)
(assume "p" "n" "nBd")
(use "RConvLimElim" (pt "M"))
(use "MProp")
(cases (pt "M p"))
;; 8,9
(assume "Useless")
(use "Truth")
;; 9
(assume "m" "Mp=Sm")
(ng #t)
(use "NatLeTrans" (pt "M0 p"))
(inst-with-to "M0Prop" (pt "p") "M0PropInst")
(simphyp-with-to "M0PropInst" "Mp=Sm" "InstInst")
(use "InstInst")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RConvLimShiftStrengthened")

;; 2023-03-12.  We strengthen RealConvLimShift by weakening its
;; premise M0 p=Pred(M p) to Pred(M p)<=M0 p.  Here we need to require
;; monotonicity for M0 rather than M

;; RealConvLimShiftStrengthened
(set-goal "all xs,y,M,M0(all n Real(xs n) -> Real y -> Mon M0 ->
 all p Pred(M p)<=M0 p ->
 RealConvLim xs y M -> RealConvLim([n]xs(Succ n))y M0)")
(assume "xs" "y" "M" "M0" "Rxs" "Ry" "M0Mon" "M0Prop" "MProp")
(intro 0)
(ng #t)
(assume "n")
(use "Rxs")
(use "Ry")
;; Mon M0
(use "M0Mon")
;; ?^6:RConvLim([n]xs(Succ n))y M0
(use "RConvLimShiftStrengthened" (pt "M"))
(use "M0Prop")
(use "RealConvLimToRConvLim")
(use "MProp")
;; Proof finished.
;; (cp)
(save "RealConvLimShiftStrengthened")

;; GeomSerRealConvLimAuxStrengthened
(set-goal "all x,p,M,y(Real x -> Real y -> 
     RealPos abs(1+ ~x)p ->
     RealConvLim(RealExp x)0 M -> 
     y eqd RealUDiv(1+ ~x)(PosS p) -> 
     RealConvLim([n]([m]1+ ~(x**m))n*y)(RealUDiv(1+ ~x)(PosS p))
     ([q]M(q+PosS p)))")
(assume "x" "p" "M" "y" "Rx" "Ry" "x/=1p" "GSeqConv" "yDef")
(simpreal (pf "(RealUDiv(1+ ~x)(PosS p))===1*(RealUDiv(1+ ~x)(PosS p))"))
(simp "yDef")
(use "RealConvLimTimesConstR")
;; 6-8
;; ?^6:RealConvLim([m]1+ ~(x**m))1 M
(use "RealConvLimCompat"
     (pt "[m]1+ ([l]~(x**l))m")  (pt "1+RealUMinus 0") (pt "M"))
;; 9-11
(ng #t)
(assume "n")
(use "RealEqRefl")
(autoreal)
(simpreal (pf "RealUMinus 0===0"))
(use "RealPlusZero")
(autoreal)
(use "RatEqvToRealEq")
(use "Truth")
;; 11
(assume "q")
(use "Truth")
;; 12
(use "RealConvLimPlusConstL")
;; 21,22
(use "RealConvLimUMinus")
(use "GSeqConv")
(use "RealRat")
;; ?^7:Real(RealUDiv(1+ ~x)(PosS p))
(use "RealUDivReal")
(autoreal)
(use "RealPosPosS")
(autoreal)
(use "x/=1p")
;; ?^8:abs(RealUDiv(1+ ~x)(PosS p))<<=2**PosS p
(simpreal "RealAbsUDiv")
(use "RealLeUDivTwoExp")
(use "RealPosPosS")
(autoreal)
(use "x/=1p")
;; ?^32:(1#2**PosS p)<<=abs(1+ ~x)
(use "RealPosToLe")
(autoreal)
(use "x/=1p")
;; ?^30:RealPos abs(1+ ~x)(PosS p)
(use "RealPosPosS")
(autoreal)
(use "x/=1p")
(autoreal)
;; ?^4:RealUDiv(1+ ~x)(PosS p)===1*RealUDiv(1+ ~x)(PosS p)
(use "RealEqSym")
(use "RealOneTimes")
(use "RealUDivReal")
(autoreal)
(use "RealPosPosS")
(autoreal)
(use "x/=1p")
;; Proof finished.
;; (cp)
(save "GeomSerRealConvLimAuxStrengthened")

;; GeomSerRealConvLimStrengthened
(set-goal "all x,p,M(Real x ->
     RealPos abs(1+ ~x)p ->
     RealConvLim(RealExp x)0 M -> 
     RealConvLim([n](1+ ~(x**n))*RealUDiv(1+ ~x)(PosS p))
     (RealUDiv(1+ ~x)(PosS p))
     ([q]M(q+PosS p)))")
(assume "x" "p" "M" "Rx" "x/=1p" "GSeqConvLim")
(simp (pf "([n](1+ ~(x**n))*RealUDiv(1+ ~x)(PosS p))eqd
           ([n](([m]1+ ~(x**m))n)*RealUDiv(1+ ~x)(PosS p))"))
(use "GeomSerRealConvLimAuxStrengthened")
;; 5-9
(use "Rx")
;; 6
(use "RealUDivReal")
(realproof)
(use "RealPosPosS")
(realproof)
(use "x/=1p")
;; 7
(use "x/=1p")
;; 8
(use "GSeqConvLim")
;; 9
(use "InitEqD")
;; 4
(ng #t)
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "GeomSerRealConvLimStrengthened")

;; GeomSerRealCauchyStrengthened
(set-goal "all x,p,M(Real x ->
 RealPos abs(1+ ~x)p ->
 RealConvLim(RealExp x)0 M -> 
 RealCauchy([n](1+ ~(x**n))*RealUDiv(1+ ~x)(PosS p))([q]M(PosS(PosS(q+p)))))")
(assume "x" "p" "M" "Rx" "x/=1p" "GeomSeqConvLimHyp")
(inst-with-to
 "RealConvLimToCauchy"
 (pt "[n](1+ ~(x**n))*RealUDiv(1+ ~x)(PosS p)")
 (pt "RealUDiv(1+ ~x)(PosS p)")
 (pt "[r]M(PosS(r+p))")
 "Inst")
(ng "Inst")
(use "Inst")
(drop "Inst")
(use "GeomSerRealConvLimStrengthened")
(use "Rx")
(use "x/=1p")
(use "GeomSeqConvLimHyp")
;; Proof finished.
;; (cp)
(save "GeomSerRealCauchyStrengthened")

;; 4.  Binomial coefficients and theorem
;; =====================================

;; Theorems in 4.  Binomial coefficients and theorem
;; RealBinomSplitAux
;; RealBinomShiftAux
;; RealBinom
;; This is the end of the old rseq.scm.

;; Instance of RealSumSplit for l:=0 and n:=1 and n0:=Succ n

;; RealBinomSplitAux
(set-goal "all xs(all n Real(xs n) ->
 all n(xs Zero+RealSum(Succ Zero)(Succ n)xs===RealSum Zero(Succ(Succ n))xs))")
(assume "xs" "Rxs" "n")
(inst-with-to "RealSumSplit" (pt "xs") "Rxs" (pt "Zero") (pt "Succ Zero")
	      (pt "Succ n") "Inst")
(ng)
(simpreal "<-" "Inst")
(simpreal "RealZeroPlus")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealBinomSplitAux")

;; Instance of RealSumShift for xs:=[m]xs(Pred m), l:=0, n:=1, n0:=n
;; RealBinomShiftAux
(set-goal "all xs(all n Real(xs n) ->
 all n RealSum Zero n xs===RealSum(Succ Zero)n([m]xs(Pred m)))")
(assume "xs" "Rxs" "n")
;; (pp "RealSumShiftUpMinus")
(inst-with-to
 "RealSumShiftUpMinus"
 (pt "xs") (pt "Succ Zero") (pt "Zero") "Rxs" (pt "n") "Inst")
(ng "Inst")
(use "Inst")
;; Proof finished.
;; (cp)
(save "RealBinomShiftAux")

;; RealBinom
(set-goal "all x,y(
     Real x -> 
     Real y -> 
     all n (x+y)**n===RealSum Zero(Succ n)([m]x**(n--m)*y**m*Choose n m))")
(assume "x" "y" "Rx" "Ry")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "n" "IH")
;; In (x+y)**Succ n i.e., (x+y)**n*x + (x+y)**n*y we treat the two summands
;; separately, using the IH in each case.
(use "RealEqTrans" (pt "(x+y)**n*x+(x+y)**n*y"))
;; 8,9
(ng #t)
(use "RealTimesPlusDistr")
(autoreal)
;; 9
(simpreal "IH")
(use "RealEqTrans"
     (pt "RealSum Zero(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)+
          RealSum Zero(Succ n)([m]x**(n--m)*y**Succ m*Choose n m)"))
;; 15,16
(use "RealPlusCompat")
;; 17,18
;; ?^17:RealSum Zero(Succ n)([m]x**(n--m)*y**m*Choose n m)*x===
;;      RealSum Zero(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)
(simpreal "RealTimesSumDistrLeft")
(bpe-ng #t)
(use "RealSumCompat")
(ng #t)
(assume "m" "Useless" "m<n+1")
(simpreal "RealTimesComm")
(simpreal "RealTimesAssoc")
(simpreal "RealTimesAssoc")
(use "RealTimesCompat")
(use "RealTimesCompat")
(simpreal "RealTimesComm")
(use "RealEqTrans" (pt "x**Succ(n--m)"))
(ng #t)
(use "RealEqRefl")
(autoreal)
(simp "SuccNatMinus")
(use "RealEqRefl")
(autoreal)
(use "NatLtSuccToLe")
(use "m<n+1")
(autoreal)
(use "RealEqRefl")
(autoreal)
(use "RatEqvToRealEq")
(use "Truth")
(autoreal)
(assume "n0")
(autoreal)
;; ?^18:RealSum Zero(Succ n)([m]x**(n--m)*y**m*Choose n m)*y===
;;      RealSum Zero(Succ n)([m]x**(n--m)*y**Succ m*Choose n m)
(simpreal "RealTimesSumDistrLeft")
(bpe-ng #t)
(use "RealSumCompat")
(ng #t)
(assume "m" "Useless" "m<n+1")
(simpreal "<-" "RealTimesAssoc")
(simpreal (pf "Choose n m*y===y*Choose n m"))
(simpreal "RealTimesAssoc")
(simpreal "RealTimesAssoc")
(use "RealEqRefl")
(autoreal)
(use "RealTimesComm")
(autoreal)
(assume "n0")
(autoreal)
;; ?^16:RealSum Zero(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)+
;;      RealSum Zero(Succ n)([m]x**(n--m)*y**Succ m*Choose n m)===
;;      RealSum Zero(Succ(Succ n))([m]x**(Succ n--m)*y**m*Choose(Succ n)m)
(use "RealEqTrans"
 (pt "x**Succ n+
      RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)+
      RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n(Pred m))"))
;; 80,81
(use "RealPlusCompat")
;; 82,83
(use "RealEqTrans"
 (pt "RealSum Zero(Succ(Succ n))([m]x**(Succ n--m)*y**m*Choose n m)"))
;; 84,85
(use "RealEqTrans"
 (pt "RealSum Zero(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)+
   x**(Succ n--(Succ n))*y**(Succ n)*Choose n(Succ n)"))
;; 86,87
(ng #t)
(simpreal "RealTimesZero")
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
;; 87
(ng #t)
(use "RealEqRefl")
(autoreal)
;; ?^85:RealSum Zero(Succ(Succ n))([m]x**(Succ n--m)*y**m*Choose n m)===
;;      x**Succ n+RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)
(simpreal (pf "x**Succ n===([m]x**(Succ n--m)*y**m*Choose n m)Zero"))
(use "RealEqSym")
(use "RealBinomSplitAux")
(assume "n0")
(autoreal)
(ng #t)
(simpreal "RealTimesOne")
(simpreal "RealTimesOne")
(use "RealEqRefl")
(autoreal)
;; ?^83:RealSum Zero(Succ n)([m]x**(n--m)*y**Succ m*Choose n m)===
;;      RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n(Pred m))
(use "RealEqTrans"
     (pt "RealSum(Succ Zero)(Succ n)
         ([m]x**(n--Pred m)*y**Succ(Pred m)*Choose n(Pred m))"))
;; 107,108
(use "RealBinomShiftAux")
(assume "m")
(autoreal)
;; ?^108:RealSum(Succ Zero)(Succ n)
;;       ([m]x**(n--Pred m)*y**Succ(Pred m)*Choose n(Pred m))===
;;       RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n(Pred m))
(use "RealSumCompat")
(ng #t)
(assume "m" "1<=m" "m<n+2")
(simp (pf "m=Succ(Pred m)"))
(ng #t)
(use "RealEqRefl")
(autoreal)
(simp "NatSuccPred")
(use "Truth")
(use "NatLtLeTrans" (pt "Succ Zero"))
(use "Truth")
(use "1<=m")
;; ?^81:x**Succ n+RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n m)+
;;      RealSum(Succ Zero)(Succ n)([m]x**(Succ n--m)*y**m*Choose n(Pred m))===
;;      RealSum Zero(Succ(Succ n))([m]x**(Succ n--m)*y**m*Choose(Succ n)m)
(simpreal "<-" "RealPlusAssoc")
(simpreal "RealSumPlus")
(bpe-ng #t)
(simpreal (pf "RealSum(Succ Zero)(Succ n)
      ([l]
        x**(Succ n--l)*y**l*Choose n l+x**(Succ n--l)*y**l*Choose n(Pred l))===
      RealSum(Succ Zero)(Succ n)
      ([l]
        x**(Succ n--l)*y**l*(Choose n l+Choose n(Pred l)))"))
;; 130,131
(simpreal (pf "RealSum(Succ Zero)(Succ n)
      ([l]x**(Succ n--l)*y**l*(Choose n l+Choose n(Pred l)))===
 RealSum(Succ Zero)(Succ n)([l]x**(Succ n--l)*y**l*(Choose(Succ n)l))"))
;; 132,133
;; ?^132:x**Succ n+
;;       RealSum(Succ Zero)(Succ n)([l]x**(Succ n--l)*y**l*Choose(Succ n)l)===
;;       RealSum Zero(Succ(Succ n))([m]x**(Succ n--m)*y**m*Choose(Succ n)m)
(simpreal "<-" "RealBinomSplitAux")
;; 134,135
(use "RealPlusCompat")
(ng #t)
(simpreal "RealTimesOne")
(simpreal "RealTimesOne")
(use "RealEqRefl")
(autoreal)
;; 137
(use "RealEqRefl")
(autoreal)
;; 135
(assume "m")
(autoreal)
;; 133
(use "RealSumCompat")
(ng #t)
(assume "m" "1<=m" "m<n+2")
(use "RealTimesCompat")
;; 149,150
(use "RealEqRefl")
(autoreal)
;; 150
(use "RealSeqEqToEq" (pt "Zero"))
(autoreal)
(ng #t)
(assume "n0" "Useless")
(simp "NatPlusComm")
(simp "<-" "NatPosToChooseSuccPred")
(use "Truth")
(use "NatLtLeTrans" (pt "Succ Zero"))
(use "Truth")
(use "1<=m")
;; 131
(use "RealSumCompat")
(ng #t)
(assume "m" "1<=m" "m<n+2")
(simpreal "<-" "RealTimesPlusDistr")
(use "RealTimesCompat")
(use "RealEqRefl")
(autoreal)
;; 170
(use "RealSeqEqToEq" (pt "Zero"))
(autoreal)
(ng #t)
(assume "n0" "Useless")
(use "NatToIntPlus")
;; 168
(autoreal)
;; 128
(assume "n0")
(autoreal)
;; 127
(assume "n0")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealBinom")

;; This is the end of the old rseq.scm.

;; RealBinomCor
(set-goal "all x,y(
     Real x -> 
     Real y -> 
     all n (x+y)**n===RealSum Zero(Succ n)([m]x**m*y**(n--m)*Choose n m))")
(assume "x" "y" "Rx" "Ry" "n")
(simpreal "RealPlusComm")
(simpreal
 (pf "RealSum Zero(Succ n)([m]x**m*y**(n--m)*Choose n m)===
      RealSum Zero(Succ n)([m]y**(n--m)*x**m*Choose n m)"))
(use "RealBinom")
(autoreal)
(use "RealSumCompat")
(ng #t)
(assume "l" "Useless1" "Useless2")
(simpreal (pf "x**l*y**(n--l)===y**(n--l)*x**l"))
(use "RealEqRefl")
(realproof)
(use "RealTimesComm")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealBinomCor")

;; 5.  Comparison and ratio test
;; =============================

;; Theorems in 5.  Comparison and ratio test
;; RComparisonTest, RealComparisonTest
;; RComparisonTestMax, RealComparisonTestMax
;; RCauchyTimesConstR, RealCauchyTimesConstR
;; RSerConvTimesConstR, RealSerConvTimesConstR
;; RSerConvShiftUp, RealSerConvShiftUp
;; RSerConvShiftDown, RealSerConvShiftDown
;; RCauchyShiftUp, RealCauchyShiftUp
;; RCauchyShiftDown, ealCauchyShiftDown
;; RCauchyExpToRSerConvExp, RealCauchyExpToRealSerConvExp
;; RealRatioTestZero
;; RealRatioTest
;; RealRatioTestMax
;; GeomSumOneHalfEq
;; GeomSumOneHalfEqRat
;; RSerConvExpOneHalf
;; ;; Q1, Q11, Q12, Q13, Q2, Q3 (~ Ratio test)
;; ;; Q4 (absolute convergence of the exponential function, with modulus)
;; RealExpSerAbsConv
;; RealExpSerConv
;; RealRatioTestMaxOneHalf

;; RComparisonTest
(set-goal "all xs,ys,M(
     all n 0<<=xs n -> 
     all n xs n<<=ys n -> 
     RSerConv ys M -> RSerConv xs M)")
(assume "xs" "ys" "M" "0<=xs" "xs<=ys" "CysM")
(intro 0)
(assume "p" "n" "m" "nBd")
(use "RealLeTrans" (pt "abs(RealSum n m ys)"))
(simpreal "RealEqAbsId")
(simpreal "RealEqAbsId")
(use "RealLeMonSum")
(assume "l" "Useless1" "Useless2")
(use "xs<=ys")
(use "RealLeTrans" (pt "RealSum n m xs"))
(use "RealLeTrans" (pt "RealSum n m([n]0)"))
(simpreal "RealSumZeros")
(use "RatLeToRealLe")
(use "Truth")
(assume "l")
(bpe-ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 16
(use "RealLeMonSum")
(assume "l" "Useless1" "Useless2")
(bpe-ng #t)
(use "0<=xs")
;; 14
(use "RealLeMonSum")
(assume "l" "Useless1" "Useless2")
(use "xs<=ys")
;; 8
(use "RealLeTrans" (pt "RealSum n m([n]0)"))
(simpreal "RealSumZeros")
(use "RatLeToRealLe")
(use "Truth")
(assume "l")
(bpe-ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 29
(use "RealLeMonSum")
(assume "l" "Useless1" "Useless2")
(use "0<=xs")
;; 6
(use "RSerConvElim" (pt "M"))
(use "CysM")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RComparisonTest")

;; 2022-12-22.  Reformulation of ComparisonTest and RatioTest which
;; allows a generalization to complex numbers: avoid 0<=xs n and use
;; abs(xs n) instead.

;; RealComparisonTest
(set-goal "all xs,ys,M(
     all n Real(xs n) ->
     all n abs(xs n)<<=ys n -> 
     RealSerConv ys M -> RealSerConv([n]abs(xs n)) M)")
(assume "xs" "ys" "M" "Rxs" "|xs|<=ys" "CysM")
(intro 0)
;; 3-5
(assume "n")
(autoreal)
;; 4
(use "RealSerConvToMon" (pt "ys"))
(use "CysM")
;; 5:RSerConv([n]abs(xs n))M
(use "RComparisonTest" (pt "ys"))
(assume "n")
(ng #t)
(use "RealLeZeroAbs")
(use "Rxs")
(use "|xs|<=ys")
(use "RealSerConvToRSerConv" (pt "ys"))
(use "CysM")
;; Proof finished.
;; (cp)
(save "RealComparisonTest")

;; 2023-04-18.  Strengthening Zero |-> n

;; RComparisonTestMax
(set-goal "all xs,ys,M,m(
     all n 0<<=xs n -> 
     all n Real(ys n) ->
     all n(m<=n -> xs n<<=ys n) -> 
     RSerConv ys M -> RSerConv xs([p]M p max m))")
(assume "xs" "ys" "M" "m" "0<=xs" "Rys" "xs<=ys" "CysM")
(intro 0)
(bpe-ng #t)
(assume "p" "n" "m0" "nBd")
(use "RealLeTrans" (pt "abs(RealSum n m0 ys)"))
(simpreal "RealEqAbsId")
(simpreal "RealEqAbsId")
(use "RealLeMonSum")
(assume "l" "n<=l" "Useless")
(use "xs<=ys")
(use"NatLeTrans" (pt "M p max m"))
(use "NatMaxUB2")
(use "NatLeTrans" (pt "n"))
(use "nBd")
(use "n<=l")
;; ?^11:0<<=RealSum n m0 ys
(use "RealLeTrans" (pt "RealSum n m0 xs"))
(use "RealLeTrans" (pt "RealSum n m0([n]0)"))
(simpreal "RealSumZeros")
(use "RatLeToRealLe")
(use "Truth")
(bpe-ng #t)
(assume "l")
(use "RatEqvToRealEq")
(use "Truth")
;; 22
(use "RealLeMonSum")
(bpe-ng #t)
(assume "l" "Useless1" "Useless2")
(use "0<=xs")
;; 20
(use "RealLeMonSum")
(assume "l" "n<=l" "Useless")
(use "xs<=ys")
(use"NatLeTrans" (pt "M p max m"))
(use "NatMaxUB2")
(use "NatLeTrans" (pt "n"))
(use "nBd")
(use "n<=l")
;; ?^9:0<<=RealSum n m0 xs
(use "RealLeTrans" (pt "RealSum n m0([n]0)"))
(simpreal "RealSumZeros")
(use "RatLeToRealLe")
(use "Truth")
(bpe-ng #t)
(assume "l")
(use "RatEqvToRealEq")
(use "Truth")
;; 40
(use "RealLeMonSum")
(assume "l" "n<=l" "Useless")
(bpe-ng #t)
(use "0<=xs")
;; 7
(use "RSerConvElim" (pt "M"))
(use "CysM")
(use "NatLeTrans" (pt "M p max m"))
(use "NatMaxUB1")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RComparisonTestMax")

;; RealComparisonTestMax
(set-goal "all xs,ys,M,m(
     all n Real(xs n) ->
     all n 0<<=ys n ->
     all n(m<=n ->  abs(xs n)<<=ys n) -> 
     RealSerConv ys M -> RealSerConv([n]abs(xs n))([p]M p max m))")
(assume "xs" "ys" "M" "m" "Rxs" "0<=ys" "|xs|<=ys" "CysM")
(intro 0)
;; 3-5
(assume "n")
(autoreal)
;; 4
(intro 0)
(bpe-ng #t)
(assume "p" "q" "p<=q")
(use "NatLeMonMax")
(use "MonElim")
(use "RealSerConvToMon" (pt "ys"))
(use "CysM")
(use "p<=q")
(use "Truth")
;; ?^5:RSerConv([n]abs(xs n))([p]M p max m)
(use "RComparisonTestMax" (pt "ys"))
(bpe-ng #t)
(assume "l")
(use "RealLeZeroAbs")
(use "Rxs")
(assume "l")
(autoreal)
(bpe-ng #t)
(use "|xs|<=ys")
(use "RealSerConvToRSerConv" (pt "ys"))
(use "CysM")
;; Proof finished.
;; (cp)
(save "RealComparisonTestMax")

;; Preparations for RatioTest

;; RCauchyTimesConstR
(set-goal "all xs,M,y,q(all n Real(xs n) -> Real y -> abs y<<=2**q -> 
 RCauchy xs M -> RCauchy([n]xs n*y)([p]M(p+q)))")
(assume "xs" "M" "y" "q" "Rxs" "Ry" "yBd" "CxsM")
(intro 0)
(assume "p" "n" "m")
(ng #t)
(assume "nBd" "mBd")
(simpreal "<-" "RealTimesUMinusId")
(simpreal "<-" "RealTimesPlusDistrLeft")
(simpreal "RealAbsTimes")
(use "RealLeTrans" (pt "RealTimes(1#2**(p+q))(2**q)"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealLeZeroAbs")
(autoreal)
(use "RCauchyElim" (pt "M"))
(use "CxsM")
(use "nBd")
(use "mBd")
(use "yBd")
;; ?^18:RealTimes(1#2**(p+q))(2**q)<<=(1#2**p)
(use "RatLeToRealLe")
(ng #t)
(simp "PosToNatPlus")
(ng #t)
(simp "PosTimesComm")
(simp "PosExpTwoPosPlus")
(simp "<-" "PosToNatPlus")
(use "Truth")
(autoreal)
;; Proof finished.
;; (cp)
(save "RCauchyTimesConstR")

;; RealCauchyTimesConstR
(set-goal "all xs,M,y,q(Real y -> abs y<<=2**q -> 
 RealCauchy xs M -> RealCauchy([n]xs n*y)([p]M(p+q)))")
(assume "xs" "M" "y" "q" "Ry" "yBd" "CxsM")
(inst-with-to "RealCauchyToReals" (pt "xs") (pt "M") "CxsM" "Rxs")
(intro 0)
;; 5-7
(assume "n")
(ng #t)
(autoreal)
;; ?^6:Mon([p]M(p+q))
(inst-with-to "RealCauchyToMon" (pt "xs") (pt "M") "CxsM" "MMon")
(intro 0)
(assume "p" "q0" "p<=q0")
(ng #t)
(use "MonElim")
(use "MMon")
(use "p<=q0")
;; ?^7:RCauchy([n]xs n*y)([p]M(p+q))
(use "RCauchyTimesConstR")
(auto)
(use "RealCauchyToRCauchy")
(use "CxsM")
;; Proof finished.
;; (cp)
(save "RealCauchyTimesConstR")

;; RSerConvTimesConstR
(set-goal "all xs,M,y,q(all n Real(xs n) -> Real y -> abs y<<=2**q -> 
 RSerConv xs M -> RSerConv([n]xs n*y)([p]M(q+p)))")
(assume "xs" "M" "y" "q" "Rxs" "Ry" "yBd" "CxsM")
(intro 0)
(assume "p" "n" "m")
(ng #t)
(assume "nBd")
;; ?^6:abs(RealSum(Succ n)m([n0]xs n0*y))<<=(1#2**p)
(simpreal "<-" "RealTimesSumDistrLeft")
;; ?^7:abs(RealSum(Succ n)m xs*y)<<=(1#2**p)
(simpreal "RealAbsTimes")
(simpreal (pf "(1#2**p)===RealTimes(1#2**(q+p))(2**q#1)"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealLeZeroAbs")
(autoreal)
(use "RSerConvElim" (pt "M"))
(use "CxsM")
(use "nBd")
(use "yBd")
;; ?^14:(1#2**p)===RealTimes(1#2**(q+p))(2**q)
(ng #t)
(use "RatEqvToRealEq")
(ng #t)
(simp "PosExpTwoPosPlus")
(use "Truth")
(autoreal)
(use "Rxs")
(use "Ry")
;; Proof finished.
;; (cp)
(save "RSerConvTimesConstR")

;; RealSerConvTimesConstR
(set-goal "all xs,M,y,q(Real y -> abs y<<=2**q -> 
 RealSerConv xs M -> RealSerConv([n]xs n*y)([p]M(q+p)))")
(assume "xs" "M" "y" "q" "Ry" "yBd" "CxsM")
(use "RealSerConvIntro")
;; 3-5
(ng #t)
(assume "n")
(use "RealTimesReal")
(use "RealSerConvToReals" (pt "M"))
(use "CxsM")
(use "Ry")
;; ?^4:Mon([p]M(q+p))
(intro 0)
(assume "p" "q0" "p<=q0")
(ng #t)
(use "MonElim")
(use "RealSerConvToMon" (pt "xs"))
(use "CxsM")
(use "p<=q0")
;; ?^5:RSerConv([n]xs n*y)([p]M(q+p))
(use "RSerConvTimesConstR")
(use "RealSerConvToReals" (pt "M"))
(use "CxsM")
(use "Ry")
(use "yBd")
(use "RealSerConvToRSerConv")
(use "CxsM")
;; Proof finished.
;; (cp)
(save "RealSerConvTimesConstR")

;; 2023-03-30
;; RSerConvShiftUp
(set-goal "all xs,M,l(all n Real(xs n) ->
 RSerConv xs M -> RSerConv([n]xs(l+n))([p]M p--l))")
(assume "xs" "M" "l" "Rxs" "CxsM")
(intro 0)
(ng #t)
(assume "p" "n" "m" "Mp-l<=n")
(simpreal "RealSumShiftUp")
(use "RSerConvElim" (pt "M"))
(use "CxsM")
(simp "NatPlusComm")
(use "NatLeTrans" (pt "M p--l+l"))
(use "NatMinusPlusLe")
(use "Mp-l<=n")
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RSerConvShiftUp")

;; RealSerConvShiftUp
(set-goal "all xs,M,l(
 RealSerConv xs M -> RealSerConv([n]xs(l+n))([p]M p--l))")
(assume "xs" "M" "l" "CxsM")
(intro 0)
;; 3-5
(bpe-ng #t)
(assume "n")
(use "RealSerConvToReals" (pt "M"))
(use "CxsM")
;; ?^4:Mon([p]M p--l)
(intro 0)
(bpe-ng #t)
(assume "p" "q" "p<=q")
(use "NatLeMonMinusLeft")
(use "MonElim")
(use "RealSerConvToMon" (pt "xs"))
(use "CxsM")
(use "p<=q")
;; ?^5:RSerConv([n]xs(l+n))([p]M p--l)
(use "RSerConvShiftUp")
(use "RealSerConvToReals" (pt "M"))
(use "CxsM")
(use "RealSerConvToRSerConv")
(use "CxsM")
;; Proof finished.
;; (cp)
(save "RealSerConvShiftUp")

;; 2023-04-06
;; RSerConvShiftDown
(set-goal "all xs,M,l(all n Real(xs n) ->
 RSerConv([n]xs(l+n))M -> RSerConv xs([p]M p+l))")
(assume "xs" "M" "l" "Rxs" "CxsM")
(intro 0)
(bpe-ng #t)
(assume "p" "n" "m" "Mp+l<=n")
(simpreal "RealSumShiftDown" (pt "l"))
;; 6-8
(use "RSerConvElim" (pt "M"))
(use "CxsM")
;; ?^10:M p<=n--l
(use "NatLePlusCancelR" (pt "l"))
(use "NatLeTrans" (pt "n"))
(use "Mp+l<=n")
(use "NatMinusPlusLe")
;; ?^8:l<=n
(use "NatLeTrans" (pt "M p+l"))
(use "Truth")
(use "Mp+l<=n")
;; 7
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RSerConvShiftDown")

;; RealSerConvShiftDown
(set-goal "all xs,M,l(all n Real(xs n) ->
 RealSerConv([n]xs(l+n))M -> RealSerConv xs([p]M p+l))")
(assume "xs" "M" "l" "Rxs" "CxsM")
(intro 0)
;; 3-5
(use "Rxs")
;; ?^4:Mon([p]M p+l)
(intro 0)
(bpe-ng #t)
(assume "p" "q" "p<=q")
(use "MonElim")
(use "RealSerConvToMon" (pt "[n]xs(l+n)"))
(use "CxsM")
(use "p<=q")
;; ?^5:RSerConv xs([p]M p+l)
(use "RSerConvShiftDown")
(use "Rxs")
(use "RealSerConvToRSerConv" (pt "[n]xs(l+n)"))
(use "CxsM")
;; Proof finished.
;; (cp)
(save "RealSerConvShiftDown")

;; RCauchyShiftUp
(set-goal "all xs,M,l(RCauchy xs M -> RCauchy([n]xs(l+n))([p]M p--l))")
(assume "xs" "M" "l" "CHyp")
(intro 0)
(bpe-ng #t)
(assume "p" "n" "m" "nBd" "mBd")
(inst-with-to "RCauchyElim" (pt "xs") (pt "M") "CHyp"
 (pt "p") (pt "l+n") (pt "l+m") "Inst")
(use "Inst")
;; ?^8:M p<=l+n
(simp "NatPlusComm")
(use "NatLeTrans" (pt "M p--l+l"))
(use "NatMinusPlusLe")
(use "nBd")
;; ?^9:M p<=l+m
(simp "NatPlusComm")
(use "NatLeTrans" (pt "M p--l+l"))
(use "NatMinusPlusLe")
(use "mBd")
;; Proof finished.
;; (cp)
(save "RCauchyShiftUp")

;; RealCauchyShiftUp
(set-goal "all xs,M,l(RealCauchy xs M -> RealCauchy([n]xs(l+n))([p]M p--l))")
(assume "xs" "M" "l" "CHyp")
(intro 0)
;; 3-5
(bpe-ng #t)
(assume "n")
(inst-with-to "RealCauchyToReals" (pt "xs") (pt "M") "CHyp" "Rxs")
(use "Rxs")
;; 4
(intro 0)
(bpe-ng #t)
(assume "p" "q" "p<=q")
(use "NatLeMonMinus")
(use "MonElim")
(use "RealCauchyToMon" (pt "xs"))
(use "CHyp")
(use "p<=q")
(use "Truth")
;; ?^5:RCauchy([n]xs(l+n))([p]M p--l)
(use "RCauchyShiftUp")
(use "RealCauchyToRCauchy")
(use "CHyp")
;; Proof finished.
;; (cp)
(save "RealCauchyShiftUp")

;; RCauchyShiftDown
(set-goal "all xs,M,l(RCauchy([n]xs(l+n))M -> RCauchy xs([p]M p+l))")
(assume "xs" "M" "l" "CHyp")
(intro 0)
(bpe-ng #t)
(assume "p" "n" "m" "nBd" "mBd")
(inst-with-to "RCauchyElim" (pt "[n]xs(l+n)") (pt "M") "CHyp"
 (pt "p") (pt "n--l") (pt "m--l") "Inst")
(bpe-ng "Inst")
(simp "<-" (pf "l+(n--l)=n"))
(simp "<-" (pf "l+(m--l)=m"))
(use "Inst")
(use "NatLePlusCancelR" (pt "l"))
(use "NatLeTrans" (pt "n"))
(use "nBd")
(use "NatMinusPlusLe")
(use "NatLePlusCancelR" (pt "l"))
(use "NatLeTrans" (pt "m"))
(use "mBd")
(use "NatMinusPlusLe")
;; ?^12:l+(m--l)=m
(simp "NatPlusComm")
(use "NatMinusPlusEq")
(use "NatLeTrans" (pt "M p+l"))
(use "Truth")
(use "mBd")
;; ?^10:l+(n--l)=n
(simp "NatPlusComm")
(use "NatMinusPlusEq")
(use "NatLeTrans" (pt "M p+l"))
(use "Truth")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RCauchyShiftDown")

;; RealCauchyShiftDown
(set-goal "all xs,M,l(all n Real(xs n) ->
 RealCauchy([n]xs(l+n))M -> RealCauchy xs([p]M p+l))")
(assume "xs" "M" "l" "Rxs" "CHyp")
(intro 0)
;; 3-6
(use "Rxs")
;; 4
(intro 0)
(bpe-ng #t)
(assume "p" "q" "p<=q")
(use "MonElim")
(use "RealCauchyToMon" (pt "[n]xs(l+n)"))
(use "CHyp")
(use "p<=q")
;; ?^5:RCauchy xs([p]M p+l)
(use "RCauchyShiftDown")
(use "RealCauchyToRCauchy")
(use "CHyp")
;; Proof finished.
;; (cp)
(save "RealCauchyShiftDown")

;; RCauchyExpToRSerConvExp
(set-goal "all x,p,M(0<<=x -> RealPos(1+ ~x)p -> 
 RCauchy(RealExp x)M -> RSerConv(RealExp x)([p0]M(PosS(p0+p))))")
(assume "x" "p" "M" "0<=x" "x<1" "MMod")
(intro 0)
(ng #t)
(assume "r" "m" "n" "mBd")
;; ?^5:abs(RealSum m n(RealExp x))<<=(1#2**r)
(assert "RealSum Zero(m+n)(RealExp x)+ ~(RealSum Zero m(RealExp x))===
         RealSum(Zero+m)n(RealExp x)")
(use "RealSumMinus")
(assume "l")
(autoreal)
;; Assertion proved.
(assume "RealSumMinusInst")
(simpreal "<-" "RealSumMinusInst")
(drop "RealSumMinusInst")
;; ?^12:abs(RealSum Zero(m+n)(RealExp x)+ ~(RealSum Zero m(RealExp x)))<<=
;; (1#2**r)
(simpreal "GeomSumEq" (pt "p"))
(simpreal "GeomSumEq" (pt "p"))
;; ?^16:abs((1+ ~(x**(m+n)))*RealUDiv(1+ ~x)p+ ~((1+ ~(x**m))*RealUDiv(1+ ~x)p))
;; <<=(1#2**r)
(simpreal "<-" (pf "(~(1+ ~(x**m))*RealUDiv(1+ ~x)p)===
                    ~((1+ ~(x**m))*RealUDiv(1+ ~x)p)"))
;; 19,20
(get 20)
(use "RealTimesUMinusId")
(autoreal)
;; ?^19:abs((1+ ~(x**(m+n)))*RealUDiv(1+ ~x)p+ ~(1+ ~(x**m))*RealUDiv(1+ ~x)p)
;; <<=(1#2**r)
(simpreal "<-" "RealTimesPlusDistrLeft")
;; ?^23:abs((1+ ~(x**(m+n))+ ~(1+ ~(x**m)))*RealUDiv(1+ ~x)p)<<=(1#2**r)
(simpreal "RealUMinusPlus")
(simpreal "RealUMinusUMinus")
(simpreal "RealPlusAssoc")
(simpreal (pf "1+ ~(x**(m+n))+ RealUMinus 1===1+RealUMinus 1+ ~(x**(m+n))"))
(simpreal "RealPlusMinusZero")
(simpreal "RealZeroPlus")
(simpreal "RealAbsTimes")
(simpreal (pf "abs(RealUDiv(1+ ~x)p)===(RealUDiv(1+ ~x)p)"))
(assert "0<<=RealUDiv(1+ ~x)p")
(use "RealPosToZeroLeUDiv")
(autoreal)
(use "x<1")
(assume "LeUDiv")
(assert "0<<=1+ ~x")
(use "RealPosToZeroLe" (pt "p"))
(autoreal)
(use "x<1")
(assume "0<=1-x")
;; ?^56:abs(~(x**(m+n))+x**m)*RealUDiv(1+ ~x)p<<=(1#2**r)
(assert "x<<=1")
(use "RealLePlusCancelR" (pt "~x"))
(autoreal)
(simpreal "RealPlusMinusZero")
(use "0<=1-x")
(autoreal)
(assume "x<=1")
;; ?^65:abs(~(x**(m+n))+x**m)*RealUDiv(1+ ~x)p<<=(1#2**r)
(use "RealLeTrans" (pt "abs(~(x**(m+n))+x**m)*1*RealUDiv(1+ ~x)p"))
(use "RealLeMonTimes")
(use "LeUDiv")
(simpreal "RealTimesOne")
(use "RealLeRefl")
(autoreal)
(simpreal "RealTimesOne")
;; ?^73:abs(~(x**(m+n))+x**m)*RealUDiv(1+ ~x)p<<=(1#2**r)
(simpreal "RealPlusComm")
(use "RealLeTrans" (pt "RealTimes(1#2**PosS(r+p))(2**PosS p)"))
(use "RealLeMonTimesTwo")
(use "RealLeZeroAbs")
(autoreal)
(use "RealPosToZeroLeUDiv")
(autoreal)
(use "x<1")
;; ?^82:abs(x**m+ ~(x**(m+n)))<<=(1#2**PosS(r+p))
(use "RCauchyElim" (pt "M"))
(auto)
(use "NatLeTrans" (pt "m"))
(use "mBd")
(use "Truth")
;; ?^83:RealUDiv(1+ ~x)p<<=2**PosS p
(use "RealLeUDivTwoExpPosS")
(use "x<1")
;; ?^93:(1#2**PosS p)<<=1+ ~x
(use "RealPosToLe")
(autoreal)
(use "x<1")
;; ?^79:RealTimes(1#2**PosS(r+p))(2**PosS p)<<=(1#2**r)
(use "RatLeToRealLe")
(ng #t)
(simp "PosExpTwoPosPlus")
(ng #t)
(simp "PosPlusComm")
(use "Truth")
(autoreal)
;; ?^46:abs(RealUDiv(1+ ~x)p)===RealUDiv(1+ ~x)p
(use "RealEqAbsId")
(use "RealPosToZeroLeUDiv")
(autoreal)
(use "x<1")
(autoreal)
;; ?^37:1+ ~(x**(m+n))+ ~1===1+ ~1+ ~(x**(m+n))
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RatEqvToRealEq")
(use "Truth")
(use "RealPlusComm")
(autoreal)
;; ?^18:RealPos abs(1+ ~x)p
(use "RealPosToPosAbs")
(use "x<1")
(autoreal)
;; ?^15:RealPos abs(1+ ~x)p
(use "RealPosToPosAbs")
(use "x<1")
(autoreal)
;; Proof finished.
;; (cp)
(save "RCauchyExpToRSerConvExp")

;; RealCauchyExpToRealSerConvExp
(set-goal "all x,p,M(0<<=x -> RealPos(1+ ~x)p -> 
 RealCauchy(RealExp x)M -> RealSerConv(RealExp x)([p0]M(PosS(p0+p))))")
(assume "x" "p" "M" "0<=x" "x<1" "MMod")
(intro 0)
;; 3-5
(assume "n")
(autoreal)
;; 4
(intro 0)
(assume "p0" "q" "p0<=q")
(ng #t)
(use "MonElim")
(use "RealCauchyToMon" (pt "RealExp x"))
(use "MMod")
(use "p0<=q")
;; ?^5:RSerConv(RealExp x)([p0]M(PosS(p0+p)))
(use "RCauchyExpToRSerConvExp")
(auto)
(use "RealCauchyToRCauchy" (pt "RealExp x"))
(auto)
;; Proof finished.
;; (cp)
(save "RealCauchyExpToRealSerConvExp")

;; In RealRatioTestZero below we use q+p0+p+1 rather than its normal form
;; PosS(q+p0+p) to make RealCauchyExpToRealSerConvExp directly usable.

;; RealRatioTestZero
(set-goal "all xs,z,p,M,q(
     all n Real(xs n) -> 
     0<<=z ->
     RealPos(1+ ~z)p ->
     RealCauchy(RealExp z)M -> 
     all n abs(xs(Succ n))<<=z*abs(xs n) ->
     abs(xs Zero)<<=2**q ->
     RealSerConv([n]abs(xs n))([p0]M(q+p0+p+1)))")
(assume "xs" "z" "p" "M" "q" "Rxs" "0<=z" "z<1" "MMod" "LeHyp" "xs0Bd")
(assert "all n abs(xs n)<<=z**n*abs(xs Zero)")
(ind)
;; 5,6
(ng #t)
(simpreal "RealOneTimes")
(use "RealLeRefl")
(autoreal)
;; 6
(assume "n" "IH")
(ng #t)
(use "RealLeTrans" (pt "z*abs(xs n)"))
(use "LeHyp")
(use "RealLeTrans" (pt "z*(z**n*abs(xs Zero))"))
(use "RealLeMonTimesR")
(use "0<=z")
(use "IH")
(simpreal "RealTimesAssoc")
(use "RealLeMonTimes")
(use "RealLeZeroAbs")
(use "Rxs")
(simpreal "RealTimesComm")
(use "RealLeRefl")
(autoreal)
;; Assertion proved.
(assume "Assertion")
(use "RealComparisonTest" (pt "[n]z**n*abs(xs Zero)"))
(assume "n")
(use "Rxs")
(ng #t)
(use "Assertion")
(drop "Assertion" "LeHyp")
(use "RealSerConvTimesConstR")
(autoreal)
(simpreal "RealEqAbsId")
(use "xs0Bd")
(use "RealLeZeroAbs")
(use "Rxs")
;;   MMod:RealCauchy(RealExp z)M
;;   xs0Bd:abs(xs Zero)<<=2**q
;; -----------------------------------------------------------------------------
;; ?^39:RealSerConv(RealExp z)([p^]M(p^ +p+1))
(ng #t)
;; ?^43:RealSerConv(RealExp z)([p0]M(PosS(p0+p)))
(use "RealCauchyExpToRealSerConvExp")
(use "0<=z")
(use "z<1")
(use "MMod")
;; Proof finished.
;; (cp)
(save "RealRatioTestZero")

;; RealRatioTest
(set-goal "all xs,z,p,M,m,q(
     all n Real(xs n) -> 
     0<<=z ->
     RealPos(1+ ~z)p ->
     RealCauchy(RealExp z)M -> 
     all n(m<=n -> abs(xs(Succ n))<<=z*abs(xs n)) ->
     abs(xs m)<<=2**q ->
     RealSerConv([n]abs(xs(n+m)))([p0]M(q+p0+p+1)+m))")
(assume "xs" "z" "p" "M" "m" "q" "Rxs" "0<=z" "z<1" "MMod" "LeHyp" "xsmBd")
(inst-with-to "RealRatioTestZero"
(pt "[n]xs(n+m)") (pt "z") (pt "p") (pt "[p]M p+m") (pt "q") "Inst")
(bpe-ng "Inst")
(use "Inst")
;; 6-11
(assume "n")
(use "Rxs")
;; 7
(use "0<=z")
;; 8
(use "z<1")
;; ?^9:RealCauchy(RealExp z)([p]M p+m)
(drop "Inst")
(intro 0)
(assume "n")
(autoreal)
(intro 0)
(bpe-ng #t)
(assume "p0" "q0" "p0<=q0")
(use "MonElim")
(use "RealCauchyToMon" (pt "RealExp z"))
(use "MMod")
(use "p0<=q0")
;; ?^16:RCauchy(RealExp z)([p]M p+m)
(use "RCauchyMon" (pt "M"))
(bpe-ng #t)
(assume "p0")
(use "Truth")
(use "RealCauchyToRCauchy")
(use "MMod")
;; ?^10:all n abs(xs(Succ n+m))<<=z*abs(xs(n+m))
(drop "Inst")
(assume "n")
(use "LeHyp")
(use "Truth")
(use "xsmBd")
;; Proof finished.
;; (cp)
(save "RealRatioTest")

;; 2023-04-08.  RealRatioTestMax with (max m) for (+ m):

;; RealRatioTestMax
(set-goal "all xs,z,p,M,m,q(
     all n Real(xs n) -> 
     0<<=z ->
     RealPos(1+ ~z)p ->
     RealCauchy(RealExp z)M -> 
     all n(m<=n -> abs(xs(Succ n))<<=z*abs(xs n)) ->
     abs(xs m)<<=2**q ->
     RealSerConv([n]abs(xs(n+m)))([p0]M(q+p0+p+1) max m))")
(assume "xs" "z" "p" "M" "m" "q" "Rxs" "0<=z" "z<1" "MMod" "LeHyp" "xsmBd")
(inst-with-to "RealRatioTestZero"
(pt "[n]xs(n+m)") (pt "z") (pt "p") (pt "[p]M p max m") (pt "q") "Inst")
(bpe-ng "Inst")
(use "Inst")
;; 6-11
(assume "n")
(use "Rxs")
;; 7
(use "0<=z")
;; 8
(use "z<1")
;; ?^9:RealCauchy(RealExp z)([p]M p max m)
(drop "Inst")
(intro 0)
(assume "n")
(autoreal)
(intro 0)
(bpe-ng #t)
(assume "p0" "q0" "p0<=q0")
(use "NatLeMonMax")
(use "MonElim")
(use "RealCauchyToMon" (pt "RealExp z"))
(use "MMod")
(use "p0<=q0")
(use "Truth")
;; ?^16:RCauchy(RealExp z)([p]M p max m)
(use "RCauchyMon" (pt "M"))
(bpe-ng #t)
(assume "p0")
(use "NatMaxUB1")
(use "RealCauchyToRCauchy")
(use "MMod")
;; ?^10:all n abs(xs(Succ n+m))<<=z*abs(xs(n+m))
(drop "Inst")
(assume "n")
(use "LeHyp")
(use "Truth")
(use "xsmBd")
;; Proof finished.
;; (cp)
(save "RealRatioTestMax")

;; GeomSumOneHalfEq
(set-goal "all n RealSum Zero n(RealExp(1#2))===2*(1+ ~((1#2)**n))")
(ind)
;; 2,3
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 3
(assume "n" "IH")
(ng #t)
(simpreal "IH")
(simpreal (pf "RealExp(1#2)n===(1#2)**n"))
(use "RatEqvToRealEq")
;; ?^11:2*(1+ ~((1#2)**n))+(1#2)**n==2*(1+ ~((1#2)**n*(1#2)))
(simprat "RatTimesPlusDistr")
(simprat "RatTimesPlusDistr")
(simp "<-" "RatPlusAssoc")
(use "RatPlusCompat")
(use "Truth")
(ng #t)
(simprat (pf "~(2*(1#2)**n)== ~((1#2)**n+(1#2)**n)"))
(ng #t)
(simprat "RatEqvPlusMinus")
(use "RatUMinusCompat")
(simp "RatTimesComm")
(use "Truth")
;; 19
(use "RatUMinusCompat")
(use "RatEqvSym")
(use "RatDoubleEqv")
;; ?^10:RealExp(1#2)n===(1#2)**n
(ind (pt "n"))
;; 26,27
(use "RatEqvToRealEq")
(use "Truth")
;; 27
(assume "m" "IHm")
(ng #t)
(simpreal "IHm")
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "GeomSumOneHalfEq")

;; GeomSumOneHalfEqRat
(set-goal "all n RealSum Zero n([m](1#2)**m)===2*(1+ ~((1#2)**n))")
(ind)
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
(assume "n" "IH")
(ng #t)
(simpreal "IH")
(use "RatEqvToRealEq")
;; ?^9:2*(1+ ~((1#2)**n))+(1#2)**n==2*(1+ ~((1#2)**n*(1#2)))
;; Now as in the proof of GeomSumOneHalfEq
(simprat "RatTimesPlusDistr")
(simprat "RatTimesPlusDistr")
(simp "<-" "RatPlusAssoc")
(use "RatPlusCompat")
(use "Truth")
(ng #t)
(simprat (pf "~(2*(1#2)**n)== ~((1#2)**n+(1#2)**n)"))
(ng #t)
(simprat "RatEqvPlusMinus")
(use "RatUMinusCompat")
(simp "RatTimesComm")
(use "Truth")
;; 17
(use "RatUMinusCompat")
(use "RatEqvSym")
(use "RatDoubleEqv")
;; Proof finished.
;; (cp)
(save "GeomSumOneHalfEqRat")

;; Special case of RealRatioTestMax for z := (1#2) and M := PosToNat

(set-goal "all xs,p,m,q,n,l(
     all n Real(xs n) -> 
     abs(xs m)<<=2**q ->
     all n abs(xs(m+n))<<=(1#2)**n*abs(xs m) ->
     (p+q+1)max m<=n ->
     RealSum(m+n)l xs<<=(1#2)**p)")

;; RSerConvExpOneHalf
(set-goal "RSerConv(RealExp(1#2))([p]PosToNat(PosS p))")
(intro 0)
(ng #t)
(assume "p" "m" "n" "mBd")
;; ?^4:abs(RealSum m n(RealExp(1#2)))<<=(1#2**p)
(use "RealLeTrans" (pt "RealSum m n([n0]abs(RealExp(1#2)n0))"))
;; 5,6
(use "RealLeAbsSum")
(assume "n0")
(autoreal)
;; ?^6:RealSum m n([n0]abs(RealExp(1#2)n0))<<=(1#2**p)
(simpreal "RealSumShiftDown" (pt "m"))
(bpe-ng #t)
;; ?^12:RealSum(m--m)n([n0]abs(RealExp(1#2)(m+n0)))<<=(1#2**p)
(simp (pf "m--m=Zero"))
;; ?^13:RealSum Zero n([n0]abs(RealExp(1#2)(m+n0)))<<=(1#2**p)
(simpreal (pf "(RealSum Zero n([n0]abs(RealExp(1#2)(m+n0))))===
               (RealSum Zero n([n0]RealExp(1#2)m*RealExp(1#2)n0))"))
;; 15,16
(simpreal "<-" "RealTimesSumDistr")
;; ?^17:RealExp(1#2)m*RealSum Zero n(RealExp(1#2))<<=(1#2**p)
(use "RealLeTrans" (pt "RealExp(1#2)m*2"))
;; 20,21
;; ?^20:RealExp(1#2)m*RealSum Zero n(RealExp(1#2))<<=RealExp(1#2)m*2
(use "RealLeMonTimesR")
;; 22,23
(use "RealExpZeroLe")
(use "RatLeToRealLe")
(use "Truth")
;; ?^23:RealSum Zero n(RealExp(1#2))<<=2
(simpreal "GeomSumOneHalfEq")
;; ?^26:2*(1+ ~((1#2)**n))<<=2
(use "RatLeToRealLe")
(simprat "RatTimesPlusDistr")
(ng #t)
;; ?^29:2+ ~(2*(1#2)**n)<=2
(use "RatLeTrans" (pt "2+RatUMinus Zero"))
(use "RatLeMonPlus")
(use "Truth")
(simp "RatLeUMinus")
;; ?^34:Zero<=2*(1#2)**n
(ind (pt "n"))
(use "Truth")
(assume "n0" "IH")
(ng #t)
(simprat (pf "0==0*(1#2)"))
(use "RatLeMonTimes")
(use "Truth")
(use "IH")
(use "Truth")
;; 31
(use "Truth")
;; ?^21:RealExp(1#2)m*2<<=(1#2**p)
(use "RealLeTrans" (pt "RealTimes(1#2**PosS p)2"))
(use "RealLeMonTimes")
(use "RatLeToRealLe")
(use "Truth")
(use "RealLeTrans" (pt "RealConstr([n](1#2**m))([p]Zero)"))
;; ?^48:RealExp(1#2)m<<=(1#2**m)
(ind (pt "m"))
(use "RatLeToRealLe")
(use "Truth")
(assume "n0" "IH")
(ng #t)
(use "RealLeTrans" (pt "RealTimes(1#2**n0)(1#2)"))
(use "RealLeMonTimes")
(use "RatLeToRealLe")
(use "Truth")
(use "IH")
(use "RatLeToRealLe")
(ng #t)
(use "Truth")
;; ?^49:(1#2**m)<<=(1#2**PosS p)
(use "RatLeToRealLe")
(ng #t)
(use "PosLeMonPosExp")
(use "mBd")
;; ?^44:RealTimes(1#2**PosS p)2<<=(1#2**p)
(use "RatLeToRealLe")
(simp "<-" "PosPlus0RewRule")
(simp "<-" "PosExpTwoPosPlus")
(ng #t)
(use "Truth")
;; 19
(assume "n0")
(autoreal)
;; ?^16:RealSum Zero n([n0]abs(RealExp(1#2)(m+n0)))===
;;      RealSum Zero n([n0]RealExp(1#2)m*RealExp(1#2)n0)
(use "RealSumCompat")
(ng #t)
(assume "l" "Useless" "l<n")
(simpreal "RealAbsExp")
(simpreal "RealEqAbsId")
(use "RealExpPlus")
(autoreal)
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
;; ?^14:m--m=Zero
(use "Truth")
;; 11
(use "Truth")
;; 10
(assume "n0")
(autoreal)
;; Proof finished.
;; (cp)
(save "RSerConvExpOneHalf")

;; 2023-10-13.

;; We prove that the exponential series is absolutly convergent, with
;; an explicitly given modulus.

;; RealExpSerAbsConvAux (was Lemma5 or Q4) directly proved, with Q1-Q3
;; inlined via assert.  RealExpSerAbsConv is essentially the same: the
;; only difference is the short conclusion (RealSerConv xs M) .

;; This will be the new RealExpSerAbsConv
;; (set-goal "all x,l,q,xs,M(
;;  Real x -> 
;;  2*abs x<<=Succ l -> 
;;  xs l<<=2**q -> 
;;  all n xs n===(1#PosF n)*abs x**n -> 
;;  all p M p=PosS(q+p)+l -> RealSerConv xs M)")

;; RealExpSerAbsConvAux (was RealExpSerAbsConv)
(set-goal "all x,xs,l,q,p,n,m(
 Real x -> 
 all n0 xs n0===(1#PosF n0)*abs x**n0 -> 
 2*abs x<<=Succ l -> 
 xs l<<=2**q -> PosS(q+p)+l<=n -> RealSum n m xs<<=(1#2)**p)")

;; We prove that the members of the exponential series for |x| are
;; non-negative, as Lemma1 (was Q13)

(assert "all x,n(Real x -> 0<<=(1#PosF n)*abs x**n)")
(assume "x" "n" "Rx")
(use "RealLeTrans" (pt "RealTimes 0 0"))
;; 5,6
(use "RatLeToRealLe")
(use "Truth")
;; 6
(use "RealLeMonTimesTwo")
;; 8-10
(use "RatLeToRealLe")
(use "Truth")
;; 0
(use "RatLeToRealLe")
(use "Truth")
;; 10
(use "RatLeToRealLe")
(use "Truth")
;; ?^11:0<<=abs x**l
(simpreal "<-" "RealAbsExp")
;; 15,16
(use "RealLeZeroAbs")
(autoreal)
;; Assertion proved.
(assume "Lemma1")

;; We prove that the members of the exponential series for |x|
;; decrease by 1/2, as Lemma2 (was Q12)

(assert "all x,n(
 Real x -> 
 abs x<<=RealTimes(1#2)(cNatPos(Succ n)) -> 
 (1#PosF(Succ n))*abs x**Succ n<<=(1#2)*((1#PosF n)*abs x**n))")
(assume "x" "n" "Rx" "nBd")
(simp "RealExp1CompRule")
(simpreal (pf "abs x**n*abs x===abs x*abs x**n"))
(simpreal "RealTimesAssoc")
(simpreal "RealTimesAssoc")
(use "RealLeMonTimes")
(simpreal "<-" "RealAbsExp")
(use "RealLeZeroAbs")
(autoreal)
;; ?^34:(1#PosF(Succ n))*abs x<<=RealTimes(1#2)(1#PosF n)
(use "RealLeTrans" (pt "(1#PosF(Succ n))*RealTimes(1#2)(cNatPos(Succ n))"))
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
(use "nBd")
;; ?^39:(1#PosF(Succ n))*RealTimes(1#2)(cNatPos(Succ n))<<=
;; RealTimes(1#2)(1#PosF n)
(simpreal "RealTimesComm")
(simpreal "<-" "RealTimesAssoc")
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
;; ?^51:RealTimes(cNatPos(Succ n))(1#PosF(Succ n))<<=(1#PosF n)
(use "RatLeToRealLe")
(ng #t)
(simp "PosTimesComm")
(use "Truth")
;; 49
(autoreal)
;; 24
(use "RealTimesComm")
(autoreal)
;; Assertion proved.
(assume "Lemma2")

;; We prove Lemma3 by induction from Lemma1 and Lemma2.  (Lemma3 was Q2)

(assert "all x,l(
 Real x -> 
 2*abs x<<=Succ l -> 
 all n (1#PosF(l+n))*abs x**(l+n)<<=(1#2)**n*((1#PosF l)*abs x**l))")
(assume "x" "l" "Rx" "lBd")
(ind)
;; 62,63
(ng #t)
;; 64
(simpreal "RealOneTimes")
(use "RealLeRefl")
(autoreal)
;; 63
(assume "n" "IH")
(simp "NatPlus1CompRule")
(use "RealLeTrans" (pt "(1#2)*((1#PosF(l+n))*abs x**(l+n))"))
;; 70,71
(use "Lemma2")
(use "Rx")
(use "RealLeTimesCancelL" (pt "RealConstr([n](2#1))([p]Zero)") (pt "1"))
;; 74-76
(autoreal)
;; 77
(ng #t)
(use "Truth")
;; ?^78:2*abs x<<=2*RealTimes(1#2)(cNatPos(Succ(l+n)))
(simpreal "RealTimesAssoc")
(ng #t)
(use "RealLeTrans" (pt "RealConstr([n]Succ l)([p]Zero)"))
;; 85,86
(use "lBd")
;; ?^86:Succ l<<=cNatPos(Succ(l+n))
(use "RatLeToRealLe")
(simp "NatPosExFree")
(simp "<-" "PosToNatToIntId")
(simp "PosToNatToPosId")
(simp "RatLe0CompRule")
(ng #t)
;; ?^93:IntLe l(l+n)
(use "IntLeTrans" (pt "l+IntZero"))
;; 94,95
(use "Truth")
;; 95
(simp "<-" "NatToIntPlus")
(use "IntLeMonPlus")
(use "Truth")
(use "Truth")
(use "Truth")
(autoreal)
;; 71
(use "RealLeTrans" (pt "(1#2)*((1#2)**n*((1#PosF l)*abs x**l))"))
;; 99,100
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
(use "IH")
;; 100
(simpreal "RealTimesAssoc")
(use "RealLeMonTimes")
;; 108,109
;; ?^108:0<<=(1#PosF l)*abs x**l
(use "Lemma1")
(use "Rx")
;; ?^109:RealTimes(1#2)((1#2)**n)<<=(1#2)**Succ n
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
(ng #t)
(simp "RatTimesComm")
(use "Truth")
;; 107
(autoreal)
;; Assertion proved.
(assume "Lemma3")

;; We prove Lemma4 which essentially is the ratio test.  (Lemma4 was Q3)

(assert "all xs,n,m(
 all n0 0<<=xs n0 -> 
 all n0 xs(n+n0)<<=(1#2)**n0*xs n -> RealSum n m xs<<=2*xs n)")
(assume "xs" "n" "m" "0<=xs" "LeHyp")
(use "RealLeTrans" (pt "RealSum n m([n0](1#2)**(n0--n)*xs n)"))
;; 119,120
(use "RealLeMonSum")
(bpe-ng #t)
(assume "l" "n<=l" "Useless")
(inst-with-to "LeHyp" (pt "l--n") "Inst")
(simphyp-with-to "Inst" (pf "n+(l--n)=l") "SimpInst")
(use "SimpInst")
(simp "NatPlusComm")
(use "NatMinusPlusEq")
(use "n<=l")
;; ?^120:RealSum n m([n0](1#2)**(n0--n)*xs n)<<=2*xs n
(simpreal (pf "RealSum n m([n0](1#2)**(n0--n)*xs n)===
               RealSum Zero m([n0](1#2)**n0*xs n)"))
;; 131,132
(get 132)
(use "RealEqSym")
(use "RealSumZeroShiftUp")
(bpe-ng #t)
(assume "n0")
(autoreal)
;; ?^131:RealSum Zero m([n0](1#2)**n0*xs n)<<=2*xs n
(simpreal (pf "RealSum Zero m([n0](1#2)**n0*xs n)===
               (RealSum Zero m([n0](1#2)**n0))*xs n"))
;; 137,138
(get 138)
(use "RealEqSym")
(use "RealTimesSumDistrLeft")
(autoreal)
(bpe-ng #t)
(assume "n0")
(autoreal)
;; ?^137:RealSum Zero m([n0](1#2)**n0)*xs n<<=2*xs n
(use "RealLeMonTimes")
(use "0<=xs")
;; ?^145:RealSum Zero m([n](1#2)**n)<<=2
(simpreal "GeomSumOneHalfEqRat")
;; ?^146:2*(1+ ~((1#2)**m))<<=2
(use "RatLeToRealLe")
(simprat "RatTimesPlusDistr")
(ng #t)
;; ?^149:2+ ~(2*(1#2)**n)<=2
(use "RatLeTrans" (pt "2+RatUMinus Zero"))
(use "RatLeMonPlus")
(use "Truth")
(simp "RatLeUMinus")
;; ?^154:Zero<=2*(1#2)**m
(ind (pt "m"))
(use "Truth")
(assume "m0" "IH")
(ng #t)
(simprat (pf "0==0*(1#2)"))
(use "RatLeMonTimes")
(use "Truth")
(use "IH")
(use "Truth")
(use "Truth")
;; Assertion proved.
(assume "Lemma4")

;; We can now prove the final goal, i.e., the absolute convergence of
;; the exponential function, with modulus.  (This was Q4).

(assume "x" "xs" "l" "q" "p" "n" "m" "Rx" "xsDef" "lBd" "qBd" "nBd")
(use "RealLeTrans" (pt "RealTimes 2((1#2)**(n--l))*xs l"))
;; 165,166
;; ?^165:RealSum n m xs<<=RealTimes 2((1#2)**(n--l))*xs l
(use "RealLeTrans" (pt "2*(xs n)"))
;; 167,168
(use "Lemma4")
;; 169,170
(assume "n0")
(simpreal "xsDef")
;; ?^172:0<<=(1#PosF n0)*abs x**n0
(use "Lemma1")
(use "Rx")
;; ?^170:all n0 xs(n+n0)<<=(1#2)**n0*xs n
(assume "n0")
(simpreal "xsDef")
(simpreal "xsDef")
(use "Lemma3")
(use "Rx")
;; ?^178:2*abs x<<=Succ n
(use "RealLeTrans" (pt "RealConstr([n]Succ l)([p]Zero)"))
(use "lBd")
(use "RatLeToRealLe")
(ng #t)
(simp "NatToIntLe")
(use "NatLeTrans" (pt "PosS(q+p)+l"))
(use "Truth")
(use "nBd")
;; ?^168:2*xs n<<=RealTimes 2((1#2)**(n--l))*xs l
(simpreal "<-" "RealTimesAssoc")
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
;; ?^191:xs n<<=(1#2)**(n--l)*xs l
(simpreal "xsDef")
(simpreal "xsDef")
(inst-with-to "Lemma3" (pt "x") (pt "l") "Rx" "lBd" (pt "n--l") "Inst")
(simphyp-with-to "Inst" (pf "l+(n--l)=n") "SimpInst")
(drop "Inst")
(use "SimpInst")
(drop "Inst")
(simp "NatPlusComm")
(use "NatMinusPlusEq")
(use "NatLeTrans" (pt "PosS(q+p)+l"))
(use "Truth")
(use "nBd")
(autoreal)
;; ?^166:RealTimes 2((1#2)**(n--l))*xs l<<=(1#2)**p
;; Now the rhs
(use "RealLeTrans" (pt "RealTimes 2((1#2)**(n--l))*2**q"))
;; 206,207
(use "RealLeMonTimesR")
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
(use "RatLeTrans" (pt "RatTimes 0 0"))
(use "Truth")
(use "RatLeMonTimesTwo")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
(use "qBd")
;; ?^207:RealTimes 2((1#2)**(n--l))*2**q<<=(1#2)**p
(simpreal "<-" "RatTimesRealTimes")
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
;; ?^220:2*(1#2)**(n--l)*2**q<=(1#2)**p
(use "RatLeTrans" (pt "2*(1#2)**PosS(q+p)*2**q"))
(use "RatLeMonTimes")
(use "Truth")
(use "RatLeMonTimesR")
(use "Truth")
;; ?^226:(1#2)**(n--l)<=(1#2)**PosS(q+p)
(simp "<-" "PosToNatToIntId")
(simp "<-" "PosToNatToIntId")
(use "RatLeMonExpDecr")
(use "Truth")
(use "Truth")
;; ?^231:PosS(q+p)<=n--l
(use "NatLePlusCancelR" (pt "l"))
(simp "NatMinusPlusEq")
(use "nBd")
;; ?^234:l<=n
(use "NatLeTrans" (pt "PosS(q+p)+l"))
(use "Truth")
(use "nBd")
;; ?^222:2*(1#2)**PosS(q+p)*2**q<=(1#2)**p
(simp "RatExpPosS")
(simp (pf "((1#2)**(q+p)*(1#2))=((1#2)*(1#2)**(q+p))"))
(simp "RatTimesAssoc")
(simprat "RatExpPosPlus")
(ng #t)
(simp "PosTimesComm")
(use "Truth")
;; ?^239:(1#2)**(q+p)*(1#2)=(1#2)*(1#2)**(q+p)
(use "RatTimesComm")
;; Proof finished.
;; (cp)
(save "RealExpSerAbsConvAux")

;; We now reformulate RealExpSerAbsConvAux using (RealSerConv xs M),
;; where M is an explicitly defined modulus.

;; RealExpSerAbsConv (was RealExpSerAbsConvCor)
(set-goal "all x,l,q,xs,M(
 Real x ->
 2*abs x<<=Succ l ->
 xs l<<=2**q ->
 all n xs n===(1#PosF n)*abs x**n -> 
 all p M p=PosS(q+p)+l ->
 RealSerConv xs M)")

;; We prove that the members of the exponential series for |x| are
;; non-negative, as Lemma1 (was Q13)

(assert "all x,n(Real x -> 0<<=(1#PosF n)*abs x**n)")
(assume "x" "n" "Rx")
(use "RealLeTrans" (pt "RealTimes 0 0"))
;; 5,6
(use "RatLeToRealLe")
(use "Truth")
;; 6
(use "RealLeMonTimesTwo")
;; 8-10
(use "RatLeToRealLe")
(use "Truth")
;; 0
(use "RatLeToRealLe")
(use "Truth")
;; 10
(use "RatLeToRealLe")
(use "Truth")
;; ?^11:0<<=abs x**l
(simpreal "<-" "RealAbsExp")
;; 15,16
(use "RealLeZeroAbs")
(autoreal)
;; Assertion proved.
(assume "Lemma1")

;; Now we can prove the final goal.

(assume "x" "l" "q" "xs" "M" "Rx" "lBd" "qBd" "xsDef" "MDef")
(intro 0)
;; 20-22
(assume "n0")
(autoreal)
;; ?^21:Mon M
(intro 0)
(assume "p" "q0" "p<=q0")
(simp "MDef")
(simp "MDef")
(use "NatLeMonPlus")
(simp "PosToNatLe")
(ng #t)
(use "p<=q0")
(use "Truth")
;; ?^22:RSerConv xs M
(intro 0)
(assume "p" "n" "m" "Mp<=n")
;; ?^33:abs(RealSum n m xs)<<=(1#2**p)
(simpreal "RealEqAbsId")
;; 34,35
(use "RealExpSerAbsConvAux" (pt "x") (pt "l") (pt "q"))
(auto)
(simp "<-" "MDef")
(use "Mp<=n")
;; ?^35:0<<=RealSum n m xs
(simpreal "<-" (pf "RealSum n m([n0]RealConstr([n1]0)([p0]Zero))===0"))
;; 42,43
(use "RealLeMonSum")
(bpe-ng #t)
(assume "l0" "Useless1" "Useless2")
(simpreal "xsDef")
(use "Lemma1")
(use "Rx")
;; 43
(use "RealSumZeros")
(bpe-ng #t)
(assume "n0")
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealExpSerAbsConv")

;; End 2023-10-13.

;; 2023-10-14

;; Same without Abs

;; RealExpSerConv
(set-goal "all x,l,q,xs,M(
 Real x -> 
 2*abs x<<=Succ l -> 
 abs(xs l)<<=2**q -> 
 all n xs n===(1#PosF n)*x**n -> 
 all p M p=PosS(q+p)+l -> RealSerConv xs M)")
(assume "x" "l" "q" "xs" "M" "Rx" "lBd" "qBd" "xsDef" "MDef")
(use "RealSerAbsConvToConv")
;; 3,4
(assume "n")
(autoreal)
;; ?^4:RealSerConv([n]abs(xs n))M
(use "RealExpSerAbsConv" (pt "x") (pt "l") (pt "q"))
(use "Rx")
(use "lBd")
(use "qBd")
(ng #t)
(assume "n")
(simpreal "xsDef")
(simpreal "RealAbsTimes")
(simpreal "RealAbsExp")
(use "RealEqRefl")
(autoreal)
(use "MDef")
;; Proof finished.
;; (cp)
(save "RealExpSerConv")

;; End 2023-10-14.

;; 2023-10-15

;; As first part of the proof of the functional equation for the
;; exponential function we prove RealExpSerConvCor.  It gives a lower
;; bound for the length l of a partial sum for exp(x+y) to ensure that
;; the difference is below (1#2**r).  The modulus in the form of a
;; lower bound for the length l of the partial sums for accuracy
;; (1#2**r) is explicitly given.

;; RealExpSerConvCor
(set-goal "all x,y,xs,ys,zs,x0,M,y0,N,z0,K,m,q,r,l(
 Real x -> 
 Real y -> 
 all n xs n===(1#PosF n)*x**n -> 
 all n ys n===(1#PosF n)*y**n -> 
 all n zs n===(1#PosF n)*(x+y)**n -> 
 RealConvLim([n]RealSum Zero n xs)x0 M -> 
 RealConvLim([n]RealSum Zero n ys)y0 N -> 
 RealConvLim([n]RealSum Zero n zs)z0 K ->
 2*abs(x+y)<<=Succ m -> 
 (1#PosF m)*(abs(x+y)**m)<<=2**q ->
 PosS(r+q)+m<=l ->
 K r<=l -> 
 abs(RealSum Zero l zs+ ~z0)<<=(1#2**r))")
(assume "x" "y" "xs" "ys" "zs" "x0" "M" "y0" "N" "z0" "K" "m" "q" "r" "l"
"Rx" "Ry" "xsDef" "ysDef" "zsDef" "Cxsx0M" "Cysy0N" "Czsz0K" "mBd" "qBd" "lBd1"
"lBd2")
(assert "RealSerConv zs([p]PosS(q+p)+m)")
(use "RealExpSerConv" (pt "x+y") (pt "m") (pt "q"))
;; 5-9
(autoreal)
;; 6
(use "mBd")
;; 7
(simpreal "zsDef")
(simpreal "RealAbsTimes")
(simpreal "RealAbsExp")
(ng #t)
(use "qBd")
(autoreal)
;; 8
(use "zsDef")
;; 9
(assume "p")
(use "Truth")
;; ?^3:RealSerConv zs([p]PosS(q+p)+m) -> abs(RealSum Zero l zs+ ~z0)<<=(1#2**r)
;; Assertion proved.
(assume "Assertion")
(inst-with-to
 "RConvLimElim" (pt "[n]RealSum Zero n zs") (pt "z0") (pt "K") "Inst")
(use "Inst")
(use "RealConvLimToRConvLim")
(use "Czsz0K")
(use "lBd2")
;; Proof finished.
;; (cp)
(save "RealExpSerConvCor")

;; As second part of the proof of the functional equation for the
;; exponential function we use (pp "RealCauchyProdLimExp") .  It says
;; that the sum of the lower triangles approximates x0*y0.  The modulus
;; in the form of a lower bound for the length l of the partial sum for
;; accuracy (1#2**r) is explicitly given.

;; Finally we only need to use (pp "RealBinom") . It says that the
;; sums of each diagonal is the nth entry of the exponential series
;; for x+y.  No modulus is needed here: we have an equality.

;; This concludes the proof of the functional equation for the exponential
;; function.

;; End 2023-10-15

;; RealRatioTestMaxOneHalf
(set-goal "all xs,l,q(
 all n Real(xs n) -> 
 all n abs(xs(l+n))<<=(1#2)**n*abs(xs l) -> 
 abs(xs l)<<=2**q -> RealSerConv([n]abs(xs(l+n)))([p]PosS(q+p)max l))")
(assume "xs" "l" "q" "Rxs" "LeHyp" "xsBd")
(intro 0)
;; 3-5
(bpe-ng #t)
(assume "n")
(autoreal)
;; 4
(intro 0)
(bpe-ng #t)
(assume "p" "q0" "p<=q0")
(use "NatLeMonMax")
(simp "PosToNatLe")
(ng #t)
(use "p<=q0")
(use "Truth")
;; ?^5:RSerConv([n]abs(xs(l+n)))([p]PosS(q+p)max l)
(intro 0)
(bpe-ng #t)
(assume "p" "n" "m" "nBd")
(simpreal (pf "abs(RealSum n m([n0]abs(xs(l+n0))))===
               RealSum n m([n0]abs(xs(l+n0)))"))
;; 18,19
;; ?^18:RealSum n m([n0]abs(xs(l+n0)))<<=(1#2**p)
(use "RealLeTrans" (pt "RealSum n m([n0](1#2)**n0*abs(xs l))"))
;; 20,21
(use "RealLeMonSum")
(bpe-ng #t)
(assume "l0" "n<=l0" "l0<n+m")
(use "LeHyp")
;; ?^21:RealSum n m([n0](1#2)**n0*abs(xs l))<<=(1#2**p)
(simpreal (pf "RealSum n m([n0](1#2)**n0*abs(xs l))===
               (RealSum n m([n0](1#2)**n0))*abs(xs l)"))
;; 25,26
(get 26)
(use "RealEqSym")
(use "RealTimesSumDistrLeft")
(autoreal)
(assume "n0")
(autoreal)
;; ?^25:RealSum n m([n0](1#2)**n0)*abs(xs l)<<=(1#2**p)
;; (xs l) should be (xs(l+n))? No, the sum is from n
(use "RealLeTrans" (pt "RealSum n m([n0](1#2)**n0)*2**q"))
;; 31,32
(use "RealLeMonTimesR")
;; ?^33:0<<=RealSum n m([n0](1#2)**n0)
(simpreal (pf "RealSum n m([n0](1#2)**n0)===
               RatSum n m([n0](1#2)**n0)"))
(get 36)
(use "RealEqSym")
(use "RatSumRealSum")
;; ?^35:0<<=RatSum n m([n0](1#2)**n0)
(use "RatLeToRealLe")
;; ?^38:0<=RatSum n m([n0](1#2)**n0)
(use "RatLeTrans" (pt "RatSum n m([n0]0)"))
(simprat "RatSumZeros")
(use "Truth")
(assume "n0")
(use "Truth")
(use "RatLeMonSum")
(bpe-ng #t)
(assume "l0" "Useless1" "Useless2")
(use "Truth")
;; 34
(use "xsBd")
;; ?^32:RealSum n m([n0](1#2)**n0)*2**q<<=(1#2**p)
(simpreal (pf "RealSum n m([n0](1#2)**n0)===
               RatSum n m([n0](1#2)**n0)"))
;; 47,48
(get 48)
(use "RealEqSym")
(use "RatSumRealSum")
;; ?^47:RealTimes(RatSum n m([n0](1#2)**n0))(2**q)<<=(1#2**p)
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
;; ?^51:RatSum n m([n0](1#2)**n0)*2**q<=(1#2**p)
(simprat (pf "RatSum n m([n0](1#2)**n0)==2*((1#2)*RatSum n m([n0](1#2)**n0))"))
(simprat "RatGeomSumEqvNoDivOneHalf")
(use "RatLeTrans" (pt "2*((1#2)**n*1)*2**q"))
(use "RatLeMonTimes")
(use "Truth")
(ng #t)
(use "RatLeTrans" (pt "2*(1#2)**n*1"))
(use "RatLeMonTimesR")
(use "RatLeTrans" (pt "RatTimes 0 0"))
(use "Truth")
(use "RatLeMonTimesTwo")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; ?^63:1+ ~((1#2)**m)<=1
(simp "RatPlusComm")
(use "RatLePlusRInv")
(use "RatLeTrans" (pt "RatPlus 0 1"))
(use "Truth")
(use "RatLeMonPlus")
(use "Truth")
(use "Truth")
;; ?^61:2*(1#2)**n*1<=2*(1#2)**n
(use "Truth")
;; ?^56:2*((1#2)**n*1)*2**q<=(1#2**p)
(ng #t)
;; ?^76:2*(1#2)**n*2**q<=(1#2**p)
(use "RatLeTrans" (pt "2*(1#2)**(PosS(q+p))*2**q"))
;; 77,78
(use "RatLeMonTimes")
(use "Truth")
(use "RatLeMonTimesR")
(use "Truth")
(simp "<-" "PosToNatToIntId")
(simp "<-" "PosToNatToIntId")
(use "RatLeMonExpDecr")
(use "Truth")
(use "Truth")
;; ?^87:PosS(q+p)<=n
(use "NatLeTrans" (pt "PosS(q+p)max l"))
(use "NatMaxUB1")
(use "nBd")
;; ?^78:2*(1#2)**PosS(q+p)*2**q<=(1#2**p)
(simp "RatExpPosS")
;; ?^90:2*((1#2)**(q+p)*(1#2))*2**q<=(1#2**p)
(ng #t)
;; ?^91:2**q*2**p<=2**(q+p)
(simp "PosExpTwoPosPlus")
(use "Truth")
;; ?^53:RatSum n m([n0](1#2)**n0)==2*((1#2)*RatSum n m([n0](1#2)**n0))
(ng #t)
(use "Truth")
;; ?^19:abs(RealSum n m([n0]abs(xs(l+n0))))===RealSum n m([n0]abs(xs(l+n0)))
(use "RealEqAbsId")
;; ?^94:0<<=RealSum n m([n0]abs(xs(l+n0)))
(use "RealLeTrans" (pt "RealSum n m([n]0)"))
(simpreal "RealSumZeros")
(use "RatLeToRealLe")
(use "Truth")
(bpe-ng #t)
(assume "n0")
(use "RatEqvToRealEq")
(use "Truth")
;; ?^96:RealSum n m([n0]0)<<=RealSum n m([n0]abs(xs(l+n0)))
(use "RealLeMonSum")
(bpe-ng #t)
(assume "l0" "Useless1" "Useless2")
;; ?^105:0<<=abs(xs(l+l0))
(use "RealLeZeroAbs")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealRatioTestMaxOneHalf")

;; 6.  Exponential series
;; ======================

;; Theorems in 7.  Exponential series
;; RESeq
;; RESeqExFree
;; REModOne
;; REModOneExFree
;; REModTwo
;; REModTwoExFree
;; REMod
;; REModExFree
;; Q4Cor
;; RealEModTwoProp
;; RealEModOneProp
;; RealLimRealCor
;; RealLimESeqMod
;; RE
;; REExFree
;; RealCauchyBdTimesCor
;; RealSumTimes
;; NatLePlusToLeMax
;; NatLtPlusToLtMax
;; RealConvLimIncrToCauchy (was ConvLimIncrToConv)
;; RealLeSumZeroAbs
;; RealConvLimPStarToCauchy (was RealConvLimPStarToConv)
;; RealSumEqSquareIncr
;; RealSumIfSplit
;; RealIfSplit
;; RealSumDiags
;; RealSquareMinusLowTriangEqUp
;; RealSquareMinusLowTriangEqUpMod
;; RealLeSumPlusMax
;; RealSumMinusSquareMod
;; RealConvLimZStar
;; RealUpperTriangLimZeroAux
;; RealLeAbsMinusZStarZMinusPStar
;; RealUpperTriangLeMinusSquare
;; RealUpperTriangLimZero
;; RealCauchyProdLim
;; RealCauchyProdLimAbs
;; IntTimesChoosePosF
;; RealTimesChoosePosF
;; RatChoosePosF
;; RSerConvLimToRConvLimSum
;; RealSerConvLimToRealConvLimSum
;; RConvLimSumToRSerConvLim
;; RealConvLimSumToRealSerConvLim
;; RealSerConvLimEq
;; RealCauchyProdLimExp
;; RealBinomPosF
;; NatFPlusLB
;; RealTimesExpDivPosFAux
;; RealExpSerEstRest

(add-program-constant "RealESeq" (py "rea=>nat=>rea"))
(add-computation-rules "RealESeq x m" "cRSum Zero(Succ m)([n](1#PosF n)*x**n)")

(set-totality-goal "RealESeq")
(fold-alltotal)
(assume "x")
(fold-alltotal)
(assume "n")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; RESeq
(set-goal "all x exl xs xs eqd RealESeq x")
(assume "x")
(intro 0 (pt "RealESeq x"))
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "RESeq")

(animate "RESeq")

;; RESeqExFree
(set-goal "all x cRESeq x eqd RealESeq x")
(assume "x")
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "RESeqExFree")

(deanimate "RESeq")

(set-totality-goal "cRESeq")
(fold-alltotal)
(assume "x")
(fold-alltotal)
(assume "n")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use the deanimated cRESeq x instead of RealESeq x

(add-program-constant "RealEModOne" (py "rea=>nat"))
(add-computation-rules
 "RealEModOne x" "PosToNat(2**Succ(cRBound x))")

(set-totality-goal "RealEModOne")
(fold-alltotal)
(assume "x")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; REModOne
(set-goal "all x exl l l eqd RealEModOne x")
(assume "x")
(intro 0 (pt "RealEModOne x"))
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "REModOne")

(animate "REModOne")

;; REModOneExFree
(set-goal "all x cREModOne x eqd RealEModOne x")
(assume "x")
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "REModOneExFree")

(deanimate "REModOne")

(set-totality-goal "cREModOne")
(fold-alltotal)
(assume "x")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use cREModOne instead of RealEModOne

(add-program-constant "RealEModTwo" (py "rea=>pos"))
(add-computation-rules
 "RealEModTwo x"
 "cNatPos(cRBound((1#PosF(cREModOne x))*abs x**cREModOne x))")

(set-totality-goal "RealEModTwo")
(fold-alltotal)
(assume "x")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; REModTwo
(set-goal "all x exl q q eqd RealEModTwo x")
(assume "x")
(intro 0 (pt "RealEModTwo x"))
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "REModTwo")

(animate "REModTwo")

;; REModTwoExFree
(set-goal "all x cREModTwo x eqd RealEModTwo x")
(assume "x")
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "REModTwoExFree")

(deanimate "REModTwo")

(set-totality-goal "cREModTwo")
(fold-alltotal)
(assume "x")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use cREModTwo instead of RealEModTwo

(add-program-constant "RealEMod" (py "rea=>pos=>nat"))
(add-computation-rules
 "RealEMod x p"
 "PosS(cREModTwo x+p)+cREModOne x")

(set-totality-goal "RealEMod")
(fold-alltotal)
(assume "x")
(fold-alltotal)
(assume "p")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; REMod
(set-goal "all x,p exl n n=RealEMod x p")
(assume "x" "p")
(intro 0 (pt "RealEMod x p"))
(use "Truth")
;; Proof finished.
;; (cp)
(save "REMod")

(animate "REMod")

;; REModExFree
(set-goal "all x,p cREMod x p=RealEMod x p")
(assume "x" "p")
(use "Truth")
;; Proof finished.
;; (cp)
(save "REModExFree")
(deanimate "REMod")

(set-totality-goal "cREMod")
(fold-alltotal)
(assume "x")
(fold-alltotal)
(assume "p")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use cREMod instead of RealEMod

;; 2023-06-03
;; RealEModTwoProp
(set-goal "all x,l,q(Real x -> l=cREModOne x -> q=RealEModTwo x ->
 (1#PosF l)*abs x**l<<=2**q)")
(assume "x" "l" "q" "Rx" "lDef" "qDef")
(simp "qDef")
(ng #t)
;; ?^4:(1#PosF l)*abs x**l<<=
;;     2**cNatPos(cRBound((1#PosF(cREModOne x))*abs x**cREModOne x))
(simp "<-" "lDef")
(use "RealLeTrans" (pt "abs((1#PosF l)*abs x**l)"))
;; 6,7
(use "RealLeIdAbs")
(autoreal)
(simp "NatPosExFree")
(simp "PosToNatToPosId")
(use "RealBoundProp1")
(autoreal)
;; Zero<cRBound((1#PosF l)*abs x**l)
(simp "RBoundExFree")
(use "Truth")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealEModTwoProp")

;; RealEModOneProp
(set-goal "all x(Real x -> 2*abs x<<=Succ(RealEModOne x))")
(assume "x" "Rx")
(use "RealLeTrans" (pt "RealConstr([n]RealEModOne x)([p]Zero)"))
;; 3,4
;; ?^3:2*abs x<<=RealEModOne x
(use "RealLeTrans" (pt "RealTimes 2(2**cRBound x)"))
;; 5,6
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
;; ?^8:abs x<<=2**cRBound x
(use "RealBoundProp1")
(use "Rx")
;; ?^6:RealTimes 2(2**cRBound x)<<=RealEModOne x
(simp "RealEModOne0CompRule")
(use "RatLeToRealLe")
(simp "NatDoubleSZero")
(simp "<-" "IntPNatToPosEqNatToInt")
(simp "NatToPosToNatId")
(use "Truth")
;; ?^15:Zero<SZero(2**cRBound x)
(use "NatLtZeroPos")
;; 4
(use "RatLeToRealLe")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealEModOneProp")

;; RealLimRealCor
(set-goal "all xs,M(
 all n Real(xs n) -> 
 all p,n,m(M p<=n -> n<=m -> abs(xs n+ ~(xs m))<<=(1#2**p)) -> 
 all p,q(p<=q -> M p<=M q) -> Real(cRLim xs M))")
(assume "xs" "M" "Rxs" "xsCs" "MMon")
(use "RealLimReal")
;; 3-5
(intro 0)
(use "Rxs")
;; 4
(intro 0)
(use "MMon")
(intro 0)
(assume "p" "n" "m" "nBd" "mBd")
(use "NatLeLeCases" (pt "n") (pt "m"))
;; 10,11
(assume "n<=m")
(use "xsCs")
(use "nBd")
(use "n<=m")
;; 11
(assume "m<=n")
(simpreal "RealAbsPlusUMinus")
(use "xsCs")
(use "mBd")
(use "m<=n")
(use "Rxs")
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RealLimRealCor")

;; RealLimESeqMod
(set-goal "all x(Real x -> Real(cRLim(cRESeq x)(cREMod x)))")

;; We first proof a Lemma (was Q4Cor)
(assert "all x,l,q,p,n,m(Real x ->
 2*abs x<<=Succ l ->
 (1#PosF l)*abs x**l<<=2**q ->
 PosS(q+p)+l<=n ->
 RealSum n m([n0](1#PosF n0)*abs x**n0)<<=(1#2)**p)")
(assume "x" "l" "q" "p" "n" "m" "Rx" "lBd" "qBd" "nBd")
(use "RealExpSerAbsConvAux" (pt "x") (pt "l") (pt "q"))
(use "Rx")
(assume "n0")
(ng #t)
(use "RealEqRefl")
(autoreal)
(use "lBd")
(use "qBd")
(use "nBd")
;; Assertion proved.
(assume "Lemma")

;; Now we can prove the final goal.
(assume "x" "Rx")
(simp "RLimExFree")
(simp "<-" "RLimExFree")
(use "RealLimRealCor")
;; 17-19
;; ?^17:all n Real(cRESeq x n)
(assume "n")
(simp "RESeqExFree")
(ng #t)
(simp "RSumExFree")
(autoreal)
;; ?^18:all p,n,m(
;;      cREMod x p<=n -> n<=m -> abs(cRESeq x n+ ~(cRESeq x m))<<=(1#2**p))
(assume "p" "n" "m" "nBd" "n<=m")
(simp "RESeqExFree")
(ng #t)
(simp "RSumExFree")
(simp "RSumExFree")
;; ?^28:abs(RealSum Zero(Succ n)([n0](1#PosF n0)*x**n0)+ 
;;          ~(RealSum Zero(Succ m)([n0](1#PosF n0)*x**n0)))<<=
;;      (1#2**p)
(simpreal "RealAbsPlusUMinus")
(simpreal "RealSumZeroMinusMod")
;; ?^32:abs(RealSum(Succ n)(Succ m--Succ n)([n0](1#PosF n0)*x**n0))<<=(1#2**p)
(ng #t)
;; ?^35:abs(RealSum(Succ n)(m--n)([n0](1#PosF n0)*x**n0))<<=(1#2**p)
;; Move abs inside
(use "RealLeTrans" (pt "(RealSum(Succ n)(m--n)([n0](1#PosF n0)*abs x**n0))"))
;; 36,37
;; ?^36:abs(RealSum(Succ n)(m--n)([n0](1#PosF n0)*x**n0))<<=
;;      RealSum(Succ n)(m--n)([n0](1#PosF n0)*abs x**n0)
(use "RealLeTrans" (pt "RealSum(Succ n)(m--n)([n0]abs((1#PosF n0)*x**n0))"))
(use "RealLeAbsSum")
(assume "n0")
(autoreal)
;; ?^39:RealSum(Succ n)(m--n)([n0]abs((1#PosF n0)*x**n0))<<=
;;      RealSum(Succ n)(m--n)([n0](1#PosF n0)*abs x**n0)
(use "RealLeMonSum")
(assume "l" "Useless1" "Useless2")
(ng #t)
(simpreal "RealAbsTimes")
(use "RealLeMonTimesTwo")
;; 48-50
(use "RealLeZeroAbs")
(autoreal)
;; 49
(use "RealLeZeroAbs")
(autoreal)
;; 50
(use "RatLeToRealLe")
(use "Truth")
;; ?^51:abs(x**l)<<=abs x**l
(simpreal "RealAbsExp")
(use "RealLeRefl")
(autoreal)
;; ?^37:RealSum(Succ n)(m--n)([n0](1#PosF n0)*abs x**n0)<<=(1#2**p)
(use "Lemma" (pt "cREModOne x") (pt "cREModTwo x"))
;; 58-61
(use "Rx")
;; ?^49:2*abs x<<=Succ(cREModOne x)
(simp "REModOneExFree")
(use "RealEModOneProp")
(use "Rx")
;; ?^60:(1#PosF(cREModOne x))*abs x**cREModOne x<<=2**cREModTwo x
(defnc "l" "cREModOne x")
(simp "<-" "lDef")
(use "RealEModTwoProp")
(use "Rx")
(simp "lDef")
(use "Truth")
(simp "REModTwoExFree")
(use "Truth")
;; ?^61:PosS(cREModTwo x+p)+cREModOne x<=Succ n
(simp "<-" "RealEMod0CompRule")
(simp "<-" "REModExFree")
(use "NatLeTrans" (pt "n"))
(use "nBd")
(use "Truth")
;; ?^34:Succ n<=Succ m
(use "n<=m")
;; 33
(assume "n0")
(autoreal)
;; ?^19:all p,q(p<=q -> cREMod x p<=cREMod x q)
(assume "p" "q" "p<=q")
(simp "REModExFree")
(simp "REModExFree")
(simp "RealEMod0CompRule")
(simp "RealEMod0CompRule")
(ng #t)
(simp "PosToNatLe")
(ng #t)
(use "p<=q")
;; Proof finished.
;; (cp)
(save "RealLimESeqMod")

;; 2023-06-04
;; We use RealE (or cRE) for the real exponential function, by defining
;; (RealE x) to be cRLim(cRESeq x)(cREMod x)

(add-program-constant "RealE" (py "rea=>rea"))
(add-computation-rules "RealE x" "cRLim(cRESeq x)(cREMod x)")

(set-totality-goal "RealE")
(fold-alltotal)
(assume "x")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; RE
(set-goal "all x exl y y eqd cRLim(cRESeq x)(cREMod x)")
(assume "x")
(intro 0 (pt "cRLim(cRESeq x)(cREMod x)"))
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "RE")

(animate "RE")

;; REExFree
(set-goal "all x cRE x eqd RealE x")
(assume "x")
(use "InitEqD")
;; Proof finished.
;; (cp)
(save "REExFree")

(deanimate "RE")

(set-totality-goal "cRE")
(fold-alltotal)
(assume "x")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; Now we can use the deanimated cRE instead of RealE.

;; 2023-06-10.  We now aim at RealCauchyProdLim and RealCauchyProdLimAbs which
;; are needed for the functional equation of the exponential function.

(libload "natrootpair.scm")

;; RealCauchyBdTimesCor
(set-goal "all xs,ys,xs0,M,ys0,N,p,q,K(
 all n Real(xs n) -> 
 all n Real(ys n) -> 
 all n xs0 n===RealSum Zero n([i]abs(xs i)) ->
 all n ys0 n===RealSum Zero n([j]abs(ys j)) ->
 RealCauchy xs0 M -> 
 RealCauchy ys0 N -> 
 all n xs0 n<<=2**p -> 
 all n ys0 n<<=2**q ->
 all r K r=N(p+r+1)max M(q+r+1) ->
 RealCauchy([n]xs0 n*ys0 n)K)")
(assume "xs" "ys" "xs0" "M" "ys0" "N" "p" "q" "K" "Rxs" "Rys" "xs0Def" "ys0Def"
	"Cxs0M" "Cys0N" "pBd" "qBd" "KDef")
(use "RealCauchyBdTimes" (pt "M") (pt "N") (pt "p") (pt "q"))
(auto)
;; ?^5:all n abs(xs0 n)<<=2**p
(assume "n")
(simpreal "xs0Def")
(simpreal "RealEqAbsId")
(simpreal "<-" "xs0Def")
(use "pBd")
;; ?^11:0<<=RealSum Zero n([i]abs(xs i))
(use "RealLeTrans" (pt "RealSum Zero n([i]0)"))
;; ?^13:0<<=RealSum Zero n([n0]0)
(ind (pt "n"))
;; 15,16
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
;; 16
(assume "n0" "IH")
(ng #t)
(simpreal "RealPlusZero")
(use "IH")
(autoreal)
;; ?^14:RealSum Zero n([n0]0)<<=RealSum Zero n([i]abs(xs i))
(use "RealLeMonSum")
(assume "m" "Useless" "m<n")
(ng #t)
(use "RealLeZeroAbs")
(use "Rxs")
;; ?^6:all n abs(ys0 n)<<=2**q
(assume "n")
(simpreal "ys0Def")
(simpreal "RealEqAbsId")
(simpreal "<-" "ys0Def")
(use "qBd")
;; ?^30:0<<=RealSum Zero n([j]abs(ys j))
(use "RealLeTrans" (pt "RealSum Zero n([j]0)"))
;; ?^32:0<<=RealSum Zero n([n0]0)
(ind (pt "n"))
;; 34,35
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
;; 35
(assume "n0" "IH")
(ng #t)
(simpreal "RealPlusZero")
(use "IH")
(autoreal)
;; ?^33:RealSum Zero n([n0]0)<<=RealSum Zero n([j]abs(ys j))
(use "RealLeMonSum")
(assume "m" "Useless" "m<n")
(ng #t)
(use "RealLeZeroAbs")
(use "Rys")
;; ?^7:all r K r=N(p+r+1)max M(q+r+1)
(use "KDef")
;; Proof finished.
;; (cp)
(save "RealCauchyBdTimesCor")

(animate "Id")

;; 2023-04-04.  New proof of RealSumTimes, now based on
;; RealSumShiftUpMinus, which is a new name for
;; RealSumShiftMinusGenNew.  RealSumShiftMinus then is a special case
;; and not needed any more.

;; RealSumTimes
(set-goal "all xs,ys(
     all n Real(xs n) -> 
     all n Real(ys n) -> 
     all n 
      RealSum Zero n xs*RealSum Zero n ys===
      RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))")
(assume "xs" "ys" "Rxs" "Rys")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "n" "IH")
(simpreal "RealSumZeroSucc")
(simpreal "RealSumZeroSucc")
(simpreal "RealTimesPlusDistr")
(simpreal "RealTimesPlusDistrLeft")
(simpreal "IH")
(drop "IH")
(simpreal "<-" "RealPlusAssoc")
(simpreal
 (pf "RealSum Zero(Succ n*Succ n)([k]xs(cL k)*ys(cR k))===
      RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+
      RealSum(n*n)(n+n+1)([k]xs(cL k)*ys(cR k))"))
;; ?^26:RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+
;;      (xs n*RealSum Zero n ys+(RealSum Zero n xs+xs n)*ys n)===
;;      RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+
;;      RealSum(n*n)(n+n+1)([k]xs(cL k)*ys(cR k))
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(simpreal (pf "RealSum Zero n ys===RealSum(n*n)n([k]ys(k--n*n))"))
;; 31,32
(get 32)
;; (use "RealSumShiftMinus")
;; works. However, we use the more general RealSumShiftUpMinus
(inst-with-to
 "RealSumShiftUpMinus"
 (pt "ys") (pt "n*n") (pt "Zero") "Rys" (pt "n") "Inst")
(use "Inst")
;; ?^31:xs n*RealSum(n*n)n([k]ys(k--n*n))+(RealSum Zero n xs+xs n)*ys n===
;;      RealSum(n*n)(n+n+1)([k]xs(cL k)*ys(cR k))
(simpreal "RealTimesSumDistr")
(bpe-ng #t)
(simpreal "<-" (pf "RealSum(n*n)n([k]xs(cL k)*ys(cR k))+
                    RealSum(n*n+n)(n+1)([k]xs(cL k)*ys(cR k))===
                     RealSum(n*n)(n+n+1)([k]xs(cL k)*ys(cR k))"))
;; 39,40
(get 40)
(simp (pf "n+n+1=n+(n+1)"))
(use "RealSumSplit")
(assume "m")
(autoreal)
(use "Truth")
;; 39
(use "RealPlusCompat")
(use "RealSumCompat")
(assume "m" "n*n<=m" "m<n*n+n")
(ng #t)
(use "RealTimesCompat")
(simp "LExFree")
(simp "CodeLUp" (pt "n"))
(use "RealEqRefl")
(use "Rxs")
(use "m<n*n+n")
(use "n*n<=m")
;; ?^51:ys(m--n*n)===ys(cR m)
(simp "RExFree")
(simp "CodeRUp" (pt "n"))
(use "RealEqRefl")
(autoreal)
(use "m<n*n+n")
(use "n*n<=m")
;;?^46:(RealSum Zero n xs+xs n)*ys n===RealSum(n*n+n)(n+1)([k]xs(cL k)*ys(cR k))
(simpreal "<-" "RealSumZeroSucc")
(simp (pf "n+1=Succ n"))
(simpreal (pf "RealSum Zero(Succ n)xs===
               RealSum(n*n+n)(Succ n)([k]xs(k--(n*n+n)))"))
;; 66,67
(get 67)
;; (use "RealSumShiftMinus")
;; works. However, we use the more general RealSumShiftUpMinus
(inst-with-to
 "RealSumShiftUpMinus"
 (pt "xs") (pt "n*n+n") (pt "Zero") "Rxs" (pt "Succ n") "Inst")
(use "Inst")
;; ?^66:RealSum(n*n+n)(Succ n)([k]xs(k--(n*n+n)))*ys n===
;;      RealSum(n*n+n)(Succ n)([k]xs(cL k)*ys(cR k))
(simpreal "RealTimesSumDistrLeft")
(use "RealSumCompat")
(assume "m" "n*n+n<=m" "m<=n*n+n+n")
(ng #t)
(use "RealTimesCompat")
;; 76,77
(simp "LExFree")
(simp "CodeLFlat" (pt "n"))
(use "RealEqRefl")
(autoreal)
(use "n*n+n<=m")
(use "NatLtSuccToLe")
(use "m<=n*n+n+n")
;; ?^77:ys n===ys(cR m)
(simp "RExFree")
(simp "CodeRFlat" (pt "n"))
(use "RealEqRefl")
(autoreal)
(use "n*n+n<=m")
(use "NatLtSuccToLe")
(use "m<=n*n+n+n")
(assume "m")
(autoreal)
;; 65
(use "Truth")
(use "Rxs")
;; 37
(assume "m")
(autoreal)
;; ?^27:RealSum Zero(Succ n*Succ n)([k]xs(cL k)*ys(cR k))===
;;      RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+
;;      RealSum(n*n)(n+n+1)([k]xs(cL k)*ys(cR k))
(use "RealEqSym")
(simp (pf "Succ n*Succ n=n*n+(n+n+1)"))
(use "RealSumZeroSplit")
(assume "m")
(autoreal)
;; ?^94:Succ n*Succ n=n*n+(n+n+1)
(use "Truth")
;; 25
(autoreal)
;; 11
(use "Rys")
;; 9
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RealSumTimes")

;; NatLePlusToLeMax
(set-goal "all n,l,i,j(l+l<=n -> n<=i+j -> l<=i max j)")
(assume "n" "l" "i" "j" "2l<=n" "n<=i+j")
(assert "l+l<=i+j")
(use "NatLeTrans" (pt "n"))
(use "2l<=n")
(use "n<=i+j")
;; Assertion proved.
(assume "l+l<=i+j")
(use "NatNotLtToLe")
(assume "i max j<l")
(assert "i+j<i+j")
(use "NatLtLeTrans" (pt "l+l"))
(use "NatLeLtTrans" (pt "(i max j)+(i max j)"))
(use "NatLeMonPlus")
(use "NatMaxUB1")
(use "NatMaxUB2")
(use "NatLtMonPlus1")
(use "i max j<l")
(use "NatLtToLe")
(use "i max j<l")
(use "l+l<=i+j")
(assume "Absurd")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "NatLePlusToLeMax")

;; NatLtPlusToLtMax
(set-goal "all n,l,i,j(l+l<=n -> n<i+j -> l<i max j)")
(assume "n" "l" "i" "j" "2l<=n" "n<i+j")

(assert "l*2<i+j")
(use "NatLeLtTrans" (pt "n"))
(use "2l<=n")
(use "n<i+j")
;; Assertion proved.
(assume "l*2<i+j")

(assert "i+j<=(i max j)*2")
(use "NatLeMonPlus")
(use "NatMaxUB1")
(use "NatMaxUB2")
;; Assertion proved.
(assume "i+j<=(i max j)*2")

(use "NatLtTimesCancelR" (pt "Succ(Succ Zero)"))
(use "Truth")
(use "NatLtLeTrans" (pt "i+j"))
(use "l*2<i+j")
(use "i+j<=(i max j)*2")
;; Proof finished.
;; (cp)
(save "NatLtPlusToLtMax")

;; 2021-01-14.  RealCauchyProduct, auxiliary lemma for both parts

;; RealConvLimIncrToCauchy (was ConvLimIncrToConv)
(set-goal "all xs,x,M,m,n,p(RealConvLim xs x M ->
 all m,n(m<=n -> xs m<<=xs n) ->
 all n xs n<<=x ->
 M p<=m ->
 m<=n ->
 xs n+ ~(xs m)<<=(1#2**p))")
(assume "xs" "x" "M" "m" "n" "p" "CxsxM" "xsIncr" "xBd" "Mp<=m" "m<=n")
(use "RealLeTrans" (pt "x+ ~(xs m)"))
(use "RealLeMonPlus")
(autoreal)
(use "xBd")
(use "RealLeTrans" (pt "abs(xs m+ ~x)"))
(simpreal "RealAbsPlusUMinus")
(use "RealLeIdAbs")
(autoreal)
(use "RConvLimElim" (pt "M"))
(use "RealConvLimToRConvLim")
(use "CxsxM")
(use "Mp<=m")
;; Proof finished.
;; (cp)
(save "RealConvLimIncrToCauchy")

;; RealLeSumZeroAbs
(set-goal "all xs,m,n(all n Real(xs n) -> m<=n ->
 RealSum Zero m([n0]abs(xs n0))<<=RealSum Zero n([n0]abs(xs n0)))")
(assume "xs" "m" "n" "Rxs" "m<=n")
(simpreal (pf "RealSum Zero n([n0]abs(xs n0))===
     RealSum Zero m([n0]abs(xs n0))+RealSum m(n--m)([n0]abs(xs n0))"))
(use "RealLeTrans" (pt "RealSum Zero m([n0]abs(xs n0))+0"))
(simpreal "RealPlusZero")
(use "RealLeRefl")
(autoreal)
(use "RealLeMonPlusR")
(autoreal)
;; ?^11:0<<=RealSum m(n--m)([n0]abs(xs n0))
(simpreal (pf "0===RealSum m(n--m)([i]0)"))
(use "RealLeMonSum")
(ng #t)
(strip)
(use "RealLeZeroAbs")
(autoreal)
(simpreal "RealSumZeros")
(use "RatEqvToRealEq")
(use "Truth")
(assume "l0")
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(simpreal "RealSumZeroSplit")
(simp "NatPlusComm")
(simp "NatMinusPlusEq")
(use "RealEqRefl")
(autoreal)
(use "m<=n")
(assume "n0")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealLeSumZeroAbs")

;; RealConvLimPStarToCauchy (was RealConvLimPStarToConv)
(set-goal "all xs,x,ys,y,M,N,p,q,K(
     all n Real(xs n) -> 
     all n Real(ys n) -> 
     Real x -> 
     Real y -> 
     RealConvLim([n]RealSum Zero n([i]abs(xs i)))x M -> 
     RealConvLim([n]RealSum Zero n([j]abs(ys j)))y N -> 
     all n RealSum Zero n([j]abs(xs j))<<=x -> 
     all n RealSum Zero n([j]abs(ys j))<<=y -> 
     all n RealSum Zero n([i]abs(xs i))<<=2**p -> 
     all n RealSum Zero n([j]abs(ys j))<<=2**q -> 
     all r K r=N(p+r+1)max M(q+r+1) -> 
     all r,m,n(
      K r<=m -> 
      m<=n -> 
      RealSum Zero(n*n)([k]abs(xs(cL k))*abs(ys(cR k)))+ 
      ~(RealSum Zero(m*m)([k]abs(xs(cL k))*abs(ys(cR k))))<<=
      (1#2**r)))")
(assume "xs" "x" "ys" "y" "M" "N" "p" "q" "K" "Rxs" "Rys" "Rx" "Ry"
"CxsxM" "CysyN" "xBd" "yBd" "xsBd" "ysBd" "KDef"
"r" "m" "n" "Kr<=m" "m<=n")
(simpreal (pf "RealSum Zero(n*n)([k]abs(xs(cL k))*abs(ys(cR k)))===
 (RealSum Zero n([i]abs(xs i)))*(RealSum Zero n([j]abs(ys j)))"))
(get 4)
(simpreal "RealSumTimes")
(ng #t)
(use "RealEqRefl")
(autoreal)
(assume "n0")
(autoreal)
(assume "n0")
(autoreal)
;; 3
(simpreal (pf "RealSum Zero(m*m)([k]abs(xs(cL k))*abs(ys(cR k)))===
(RealSum Zero m([i]abs(xs i)))*(RealSum Zero m([j]abs(ys j)))"))
(get 13)
(simpreal "RealSumTimes")
(ng #t)
(use "RealEqRefl")
(autoreal)
(assume "n0")
(autoreal)
(assume "n0")
(autoreal)
;; 12
(use "RealLeTrans"
     (pt "RealSum Zero n([i]abs(xs i))*RealSum Zero n([j]abs(ys j))+
          (~(RealSum Zero n([i]abs(xs i))*RealSum Zero m([j]abs(ys j)))+
            (RealSum Zero n([i]abs(xs i))*RealSum Zero m([j]abs(ys j))))+
          ~(RealSum Zero m([i]abs(xs i))*RealSum Zero m([j]abs(ys j)))"))
(simpreal (pf "~(RealSum Zero n([i]abs(xs i))*RealSum Zero m([j]abs(ys j)))+
            (RealSum Zero n([i]abs(xs i))*RealSum Zero m([j]abs(ys j)))===
            RealSum Zero n([i]abs(xs i))*RealSum Zero m([j]abs(ys j))+
            ~(RealSum Zero n([i]abs(xs i))*RealSum Zero m([j]abs(ys j)))"))
(simpreal "RealPlusMinusZero")
(simpreal "RealPlusZero")
(use "RealLeRefl")
(autoreal)
(use "RealPlusComm")
(autoreal)
;; 22
(simpreal "RealPlusAssoc")
(simpreal "<-" "RealTimesIdUMinus")
(simpreal "<-" "RealTimesPlusDistr")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealTimesUMinusId")
(simpreal "<-" "RealTimesPlusDistrLeft")
;; ?^50:RealSum Zero n([i]abs(xs i))*
;;      (RealSum Zero n([j]abs(ys j))+ ~(RealSum Zero m([j]abs(ys j))))+
;;      (RealSum Zero n([i]abs(xs i))+ ~(RealSum Zero m([i]abs(xs i))))*
;;      RealSum Zero m([j]abs(ys j))<<=
;;      (1#2**r)
(use "RealLeTrans"
     (pt "RealTimes(2**p)(1#2**(p+r+1))+RealTimes(1#2**(q+r+1))(2**q)"))
;; 54,55
(use "RealLeMonPlusTwo")
(use "RealLeMonTimesTwo")
;; ?^58:0<<=RealSum Zero n([i]abs(xs i))
(simpreal (pf "0===RealSum Zero n([i]0)"))
(use "RealLeMonSum")
(ng #t)
(strip)
(use "RealLeZeroAbs")
(autoreal)
(simpreal "RealSumZeros")
(use "RatEqvToRealEq")
(use "Truth")
(assume "l")
(use "RatEqvToRealEq")
(use "Truth")
;; ?^59:0<<=RealSum Zero n([j]abs(ys j))+ ~(RealSum Zero m([j]abs(ys j)))
(use "RealLePlusUMinusR")
(autoreal)
(ng #t)
(simpreal "RealPlusZero")
;;   m<=n:m<=n
;; -----------------------------------------------------------------------------
;; ?^77:RealSum Zero m([n0]abs(ys n0))<<=RealSum Zero n([n0]abs(ys n0))
(use "RealLeSumZeroAbs")
(use "Rys")
(use "m<=n")
(autoreal)
(use "xsBd")
;; ?^61:RealSum Zero n([j]abs(ys j))+ ~(RealSum Zero m([j]abs(ys j)))<<=
;;      (1#2**(p+r+1))
(assert "([n0]RealSum Zero n0([j]abs(ys j)))n+
 ~(([n0]RealSum Zero n0([j]abs(ys j)))m)<<=(1#2**(p+r+1))")
(use-with
 "RealConvLimIncrToCauchy"
(pt "[n]RealSum Zero n([j]abs(ys j))")
(pt "y") (pt "N") (pt "m") (pt "n") (pt "p+r+1") "?" "?" "?" "?" "?")
;; 83-87
(use "CysyN")
;; 84
(assume "m0" "n0" "m0<=n0")
(ng #t)
;; ?^89:RealSum Zero m0([n]abs(ys n))<<=RealSum Zero n0([n]abs(ys n))
(use "RealLeSumZeroAbs")
(use "Rys")
(use "m0<=n0")
;; ?^85:all n ([n0]RealSum Zero n0([j]abs(ys j)))n<<=y
(ng #t)
(use "yBd")
;; 86
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB1")
(use "Kr<=m")
(use "m<=n")
;; 81
(ng #t)
(auto)
;; 57
(use "RealLeMonTimesTwo")
;; 97-100
;; ?^97:0<<=RealSum Zero n([i]abs(xs i))+ ~(RealSum Zero m([i]abs(xs i)))
(use "RealLePlusUMinusR")
(autoreal)
(ng #t)
(simpreal "RealPlusZero")
;;   m<=n:m<=n
;; -----------------------------------------------------------------------------
;; ?^105:RealSum Zero m([n0]abs(xs n0))<<=RealSum Zero n([n0]abs(xs n0))
(use "RealLeSumZeroAbs")
(use "Rxs")
(use "m<=n")
(autoreal)
;; ?^98:0<<=RealSum Zero m([j]abs(ys j))
(simpreal (pf "0===RealSum Zero m([i]0)"))
(use "RealLeMonSum")
(ng #t)
(strip)
(use "RealLeZeroAbs")
(autoreal)
(simpreal "RealSumZeros")
(use "RatEqvToRealEq")
(use "Truth")
(assume "l")
(use "RatEqvToRealEq")
(use "Truth")
;; ?^99:RealSum Zero n([i]abs(xs i))+ ~(RealSum Zero m([i]abs(xs i)))<<=
;;      (1#2**(q+r+1))
(assert "([n0]RealSum Zero n0([i]abs(xs i)))n+
 ~(([n0]RealSum Zero n0([i]abs(xs i)))m)<<=(1#2**(q+r+1))")
(use-with
 "RealConvLimIncrToCauchy"
(pt "[n]RealSum Zero n([i]abs(xs i))")
(pt "x") (pt "M") (pt "m") (pt "n") (pt "q+r+1") "?" "?" "?" "?" "?")
;; 122-126
(use "CxsxM")
;;123
(assume "m0" "n0" "m0<=n0")
(ng #t)
(use "RealLeSumZeroAbs")
(use "Rxs")
(use "m0<=n0")
;; 124
(ng #t)
(assume "n0")
(use "xBd")
(use "NatLeTrans" (pt "K r"))
(simp "KDef")
(use "NatMaxUB2")
(use "NatLeTrans" (pt "m"))
(use "Kr<=m")
(use "Truth")
(use "m<=n")
;; 120
(auto)
;; ?^55:RealTimes(2**p)(1#2**(p+r+1))+RealTimes(1#2**(q+r+1))(2**q)<<=(1#2**r)
(use "RatLeToRealLe")
(simprat "<-" "RatPlusHalfExpPosS")
(ng #t)
(use "PosLeMonPlus")
;; 141,142
(simp "PosTimesComm")
(simp "<-" "PosTimesAssoc")
(simp "<-" "PosTimesAssoc")
(use "PosLeMonTimes")
(use "Truth")
(simp (pf "2**PosS(q+r)*2**PosS r=2**PosS r*2**PosS(q+r)"))
(simp "PosTimesAssoc")
(use "PosLeMonTimes")
;; ?^151:2**p*2**PosS r<=2**PosS(p+r)
(simp "PosSSucc")
(simp "PosSSucc")
(ng #t)
(simp "PosToNatPlus")
(simp "PosExpTwoNatPlus")
(use "Truth")
;; 152
(use "Truth")
;; 149
(use "PosTimesComm")
;; 142
(simp "PosTimesComm")
(simp "<-" "PosTimesAssoc")
(simp "<-" "PosTimesAssoc")
(use "PosLeMonTimes")
(use "Truth")
(simp (pf "2**PosS(p+r)*2**PosS r=2**PosS r*2**PosS(p+r)"))
(simp (pf "2**PosS(p+r)*2**PosS(q+r)=2**PosS(q+r)*2**PosS(p+r)"))
(simp "PosTimesAssoc")
(use "PosLeMonTimes")
(simp "PosSSucc")
(simp "PosSSucc")
(ng #t)
(simp "PosToNatPlus")
(simp "PosExpTwoNatPlus")
(use "Truth")
(use "Truth")
(use "PosTimesComm")
(use "PosTimesComm")
;; ?^53:Real(RealSum Zero m([j]abs(ys j)))
(autoreal)
;; Proof finished.
;; (cp)
(save "RealConvLimPStarToCauchy")

;; Will need: RealSumDiags below.  For RealSumDiags we will also need
;; (pp "RealIfImpToIfIf")

;; all x(
;;  Real x -> 
;;  all boole,boole0(
;;   (boole -> boole0) -> [if boole0 [if boole x 0] 0]===[if boole x 0]))

;; Moreover we need a special lemma refering to the root based pair
;; code in lib/natrootpair.scm: Conditional sums over squares can be
;; extended provided the condition only holds in the original square

;; RealSumEqSquareIncr
(set-goal "all nat=>nat=>nat=>boole,m,n,xs(all n Real(xs n) ->
 all i,j,n(nat=>nat=>nat=>boole i j n -> i max j<n) ->
 m<=n ->
 RealSum Zero(m*m)([k][if (nat=>nat=>nat=>boole(cL k)(cR k)m) (xs k) 0])===
 RealSum Zero(n*n)([k][if (nat=>nat=>nat=>boole(cL k)(cR k)m) (xs k) 0]))")
(assume "nat=>nat=>nat=>boole" "m" "n" "xs" "Rxs" "CondToBd" "m<=n")
(use "RealEqTrans"
 (pt "RealSum Zero(m*m)([k][if (nat=>nat=>nat=>boole(cL k)(cR k)m) (xs k) 0])+
 RealSum(m*m)(n*n--m*m)([k][if (nat=>nat=>nat=>boole(cL k)(cR k)m) (xs k) 0])"))
;; 3,4
(simpreal (pf "RealSum(m*m)(n*n--m*m)
 ([k][if ((nat=>nat=>nat=>boole)(cL k)(cR k)m) (xs k) 0])===0"))
(use "RealEqSym")
(use "RealPlusZero")
(autoreal)
;; 6
(use "RealSumZerosSharp")
;; 9,10
(assume "l")
(ng #t)
(autoreal)
;; 10
(assume "k" "m*m<=k" "k<n*n")
(bpe-ng #t)
(cases (pt "(nat=>nat=>nat=>boole)(cL k)(cR k)m"))
;; 14,15
(assume "fijm")
(inst-with-to "CondToBd" (pt "cL k") (pt "cR k") (pt "m") "fijm" "Inst")
(inst-with-to "LtMaxCodeLRIdToLtIdSquare" (pt "k") (pt "m") "Inst" "k<m*m")
(assert "k<k")
(use "NatLtLeTrans" (pt "m*m"))
(use "k<m*m")
(use "m*m<=k")
(assume "Absurd")
(use "EfRealEq")
(use "Absurd")
;; 15
(assume "Useless")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(use "RealEqTrans"
  (pt "RealSum Zero(m*m+(n*n--m*m))
       ([k][if ((nat=>nat=>nat=>boole)(cL k)(cR k)m) (xs k) 0])"))
;; 31,32
(use "RealSumZeroSplit")
(assume "k")
(autoreal)
;; 32
(simp (pf "m*m+(n*n--m*m)=n*n"))
(use "RealEqRefl")
(autoreal)
;; ?^36:m*m+(n*n--m*m)=n*n
(simp "NatPlusComm")
(use "NatMinusPlusEq")
(use "NatLeMonTimes")
(use "m<=n")
(use "m<=n")
;; Proof finished.
;; (cp)
(save "RealSumEqSquareIncr")

;; RealSumIfSplit
(set-goal "all ps,qs,zs(
 all n(ps n -> qs n -> F) ->
 all n Real(zs n) ->  all m(
 RealSum Zero m([n][if (ps n) (zs n) 0])+
 RealSum Zero m([n][if (qs n) (zs n) 0])===
 RealSum Zero m([n][if (ps n orb qs n) (zs n) 0])))")
(assume "ps" "qs" "zs" "ps cap qs=0" "Rzs")
(ind)
;; 3,4
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simpreal "<-" "IH")
(drop "IH")

(assert
"[if (ps m orb qs m) (zs m) 0]===[if (ps m) (zs m) 0]+[if (qs m) (zs m) 0]")
(cases (pt "ps m"))
;; 13,14
(assume "ps m")
(ng #t)
(cases (pt "qs m"))
;; 17,18
(assume "qs m")
(inst-with-to "ps cap qs=0" (pt "m") "ps m" "qs m" "Absurd")
(efproof)
;; 18
(assume "Useless")
(ng #t)
(use "RealEqSym")
(use "RealPlusZero")
(autoreal)
;; 14
(assume "Useless")
(ng #t)
(use "RealEqSym")
(use "RealZeroPlus")
(autoreal)
;; Assertion proved.
(assume "Assertion")
;; 30
(simpreal "Assertion")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealEqRefl")
(autoreal)
(use "RealPlusComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumIfSplit")

;; RealIfSplit
(set-goal "all x(Real x -> all boole,boole0(
 (boole -> boole0 -> F) ->
 [if boole x 0]+[if boole0 x 0]===[if (boole orb boole0) x 0]))")
(assume "x" "Rx")
(cases)
;; 3,4
(cases)
;; 5,6
(assume "AbsurdImp")
(assert "F")
(use "AbsurdImp")
(use "Truth")
(use "Truth")
(assume "Absurd")
(efproof)
;; 6
(assume "Useless")
(ng #t)
(use "RealPlusZero")
(use "Rx")
;; 4
(cases)
(assume "Useless")
(ng #t)
(use "RealZeroPlus")
(use "Rx")
;; 17
(assume "Useless")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealIfSplit")

;; RealSumDiags
(set-goal "all xs,ys(
     all n Real(xs n) -> 
     all n Real(ys n) -> 
     all n 
      RealSum Zero(Succ n)
      ([m]
        RealSum Zero(Succ(m*m+m+m))
        ([k][if (cL k+cR k=m) (xs(cL k)*ys(cR k)) 0]))===
      RealSum Zero(Succ(n*n+n+n))
      ([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0]))")
(assume "xs" "ys" "Rxs" "Rys")
(ind)
;; 3,4
(ng #t)
(simpreal "RealZeroPlus")
(simpreal "RealZeroPlus")
(use "RealEqRefl")
(autoreal)
;; 4
(assume "n" "IH")
(simpreal "RealSumZeroSucc")
(simpreal "IH")
(drop "IH")
(bpe-ng #t)
;; ?^16:RealSum Zero(Succ(n*n+n+n))
;;      ([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0])+
;;      RealSum Zero(Succ(Succ n*Succ n+Succ n+Succ n))
;;      ([k][if (cL k+cR k=Succ n) (xs(cL k)*ys(cR k)) 0])===
;;      RealSum Zero(Succ(Succ n*Succ n+Succ n+Succ n))
;;      ([k][if (cL k+cR k<=Succ n) (xs(cL k)*ys(cR k)) 0])
(simpreal
   (pf "RealSum Zero(Succ(n*n+n+n))
        ([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0])===
        RealSum Zero(Succ(Succ n*Succ n+Succ n+Succ n))
        ([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0])"))
;; 17,18
(simpreal "RealSumPlus")
(bpe-ng #t)
(use "RealSumCompat")
(bpe-ng #t)
(assume "k" "Useless1" "Useless2")
(simp "<-" (pf "(cL k+cR k<=n)orb(cL k+cR k=Succ n)eqd(cL k+cR k<=Succ n)"))
;; ?^26:[if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0]+
;;      [if (cL k+cR k=Succ n) (xs(cL k)*ys(cR k)) 0]===
;;      [if (cL k+cR k<=n orb cL k+cR k=Succ n) (xs(cL k)*ys(cR k)) 0]

(use "RealIfSplit")
(autoreal)
;; 29
(assume "LeH" "EqH")
(simphyp-with-to "LeH" "EqH" "Absurd")
(ng "Absurd")
(use "Absurd")
;; ?^27:(cL k+cR k<=n orb cL k+cR k=Succ n)eqd(cL k+cR k<=Succ n)
(use "BooleEqToEqD")
(cases (pt "cL k+cR k<=n"))
;; 35,36
(assume "LeH")
(ng #t)
(simp (pf "cL k+cR k<=Succ n"))
(use "Truth")
(use "NatLeTrans" (pt "n"))
(use "LeH")
(use "Truth")
;; 36
(assume "NotLeH")
(ng #t)
(use "BooleAeqToEq")
;; 45,46
(assume "EqH")
(simp "EqH")
(use "Truth")
;; 46
(assume "LeH")
(use "NatLeAntiSym")
(use "LeH")
(use "NatLtToSuccLe")
(use "NatNotLeToLt")
(use "NotLeH")
;; 21
(assume "n0")
(autoreal)
;; 20
(assume "n0")
(autoreal)

;; ?^18:RealSum Zero(Succ(n*n+n+n))
;;      ([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0])===
;;      RealSum Zero(Succ(Succ n*Succ n+Succ n+Succ n))
;;      ([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0])
(defnc "zs" "[k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0]")
(assert "all n Real(zs n)")
(assume "n0")
(simp "zsDef")
(realproof)
(assume "Rzs")
(simp "<-" "zsDef")

;; ?^68:RealSum Zero(Succ(n*n+n+n))zs===
;;      RealSum Zero(Succ(Succ n*Succ n+Succ n+Succ n))zs
(simp (pf "Succ(Succ n*Succ n+Succ n+Succ n)=Succ(n*n+n+n)+((n+1)+(n+1)+1)"))
;; 69,70
(simpreal "<-" "RealSumZeroSplit")
(simpreal (pf "RealSum(Succ(n*n+n+n))(n+1+(n+1)+1)zs===0"))
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
;; RealSum(Succ(n*n+n+n))(n+1+(n+1)+1)zs===0
(simp "zsDef")
(use "RealEqTrans" (pt "RealSum(Succ(n*n+n+n))(n+1+(n+1)+1)([k]0)"))
;; 79,80
(use "RealSumCompat")
(assume "k" "(n+1)^2<=k" "k<(n+2)^2")
(bpe-ng #t)
(cut "cL k+cR k<=n -> F")
;; 84,85
(assume "FH")
(simp "FH")
(use "RatEqvToRealEq")
(use "Truth")
;; ?^85:cL k+cR k<=n -> F
(cut "n<cL k+cR k")
(assume "<H" "<=H")
(assert "n<n")
(use "NatLtLeTrans" (pt "cL k+cR k"))
(use "<H")
(use "<=H")
(assume "Absurd")
(use "Absurd")
;; ?^90:n<cL k+cR k
(cases (pt "k<(n+1)*(n+1)+(n+1)"))
;; 97,98
(assume "k<(n+1)^2+n+1")
(cut "cL k=n+1")
(assume "EqH")
(simp "EqH")
(use "NatLtLeTrans" (pt "n+1"))
(use "Truth")
(use "Truth")
(simp "LExFree")
;; ?^104:CodeL k=n+1
(use "CodeLUp")
(use "(n+1)^2<=k")
(use "k<(n+1)^2+n+1")
;; 98
(assume "k<(n+1)^2+n+1 -> F")
(cut "cR k=n+1")
(assume "EqH")
(simp "EqH")
(use "NatLtLeTrans" (pt "n+1"))
(use "Truth")
(use "Truth")
(simp "RExFree")
;; ?^116:CodeR k=n+1
(use "CodeRFlat")
;; 117,118
(use "NatLtSuccToLe")
(ng "k<(n+2)^2")
(ng #t)
(use "k<(n+2)^2")
;; 118
(use "NatNotLtToLe")
(use "k<(n+1)^2+n+1 -> F")
;; 80
(use "RealSumZeros")
(assume "n0")
(use "RatEqvToRealEq")
(use "Truth")
;; 72
(use "Rzs")
;; 70
(use "Truth")
;; 13
(assume "n0")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumDiags")

;; (pp "RealSumDiags")

;; 2023-09-17.  New attempt for the adaption of librseq9.scm to the new
;; RealSumDiags.  

;; We aim at RealZerSeqZStarMinusZ, i.e., that |Z^*_n - Z_n| is a zero
;; sequence.  The proof is split into a =-part and an estimate.  We
;; begin with the =-part.

;; We first show that the nth square minus the nth lower triangle
;; equals the nth upper triangle.

;; 2023-09-21.  Restoration of the old RealSquareMinusLowTriangEqUp
;; from librseq9.scm.  Need (n<=cL k+cR k) in the conclusion, but not
;; (n<cL k+cR k)

;; RealSquareMinusLowTriangEqUp
(set-goal "all xs,ys,n(all n Real(xs n) -> all n Real(ys n) ->
 (RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))+
 ~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0]))===
 RealSum Zero(n*n)([k][if (n<=cL k+cR k) (xs(cL k)*ys(cR k)) 0]))")
(assume "xs" "ys" "n" "Rxs" "Rys")
(use "RealEqvPlusCancelR"
     (pt "(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0]))"))
(autoreal)
(simpreal "RealEqvPlusMinus")
(simpreal "RealSumPlus")
(use "RealSumCompat")
(assume "m" "Useless" "m<n*n")
(bpe-ng #t)
;; ?^15:xs(cL m)*ys(cR m)===
;;      [if (n<=cL m+cR m) (xs(cL m)*ys(cR m)) 0]+
;;      [if (cL m+cR m<n) (xs(cL m)*ys(cR m)) 0]
(simpreal "RealPlusComm")
(use "RealEqSym")
(use "RealPlusIfNatLtLe")
(autoreal)
(assume "m")
(autoreal)
(assume "m")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSquareMinusLowTriangEqUp")

;; End of restoration of RealSquareMinusLowTriangEqUp 2023-09-21

;; 2023-02-03.   We modify RealSquareMinusLowTriangEqUp to make it applicable
;; in the present setting (m*m<=k replaced by m<=cL k max cR k) and
;; simplifying the goal (xs(cL k)*ys(cR k) replaced by xss(cL k)(cR k))

(add-var-name "xss" (py "nat=>nat=>rea"))

;; 2023-09-21.  Restoration of the old RealSquareMinusLowTriangEqUpMod
;; from librseq9.scm.  Need (n<=cL k+cR k) in the conclusion, but not
;; (n<cL k+cR k)

;; RealSquareMinusLowTriangEqUpMod
(set-goal "all xss,n(all n,m Real(xss n m) ->
 RealSum Zero(n*n)([k]xss(cL k)(cR k))+
 ~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xss(cL k)(cR k)) 0]))===
 RealSum Zero(n*n)([k][if (n<=cL k+cR k) (xss(cL k)(cR k)) 0]))")
(assume "xss" "n" "Rxss")
(use "RealEqvPlusCancelR"
     (pt "(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xss(cL k)(cR k)) 0]))"))
(autoreal)
(simpreal "RealEqvPlusMinus")
(simpreal "RealSumPlus")
(use "RealSumCompat")
(assume "m" "Useless" "m<n*n")
(bpe-ng #t)
;; ?^15:xss(cL m)(cR m)===
;;      [if (n<=cL m+cR m) (xss(cL m)(cR m)) 0]+
;;      [if (cL m+cR m<n) (xss(cL m)(cR m)) 0]
(simpreal "RealPlusComm")
(use "RealEqSym")
(use "RealPlusIfNatLtLe")
(autoreal)
(assume "m")
(autoreal)
(assume "m")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSquareMinusLowTriangEqUpMod")

;; End of restoration 2023-09-21

;; 2023-02-03.  Reformulation without abs and with xss

;; RealLeSumPlusMax
(set-goal "all xss,n,m(
     m+m<=n ->
     all n,m 0<<=xss n m -> 
     RealSum Zero(n*n)([k][if (n<cL k+cR k) (xss(cL k)(cR k)) 0])<<=
     RealSum Zero(n*n)([k][if (m<cL k max cR k) (xss(cL k)(cR k)) 0]))")
(assume "xss" "n" "m" "2m<=n" "0<=xss")
(use "RealLeMonSum")
(assume "l" "Useless" "l<=n*n")
(bpe-ng #t)
(use "RealIfImpToLe")
(use "0<=xss")
(use "NatLtPlusToLtMax")
(use "2m<=n")
;; Proof finished.
;; (cp)
(save "RealLeSumPlusMax")

;; 2023-01-28.  We modify RealSumMinusSquare:

;; RealSumMinusSquareMod
(set-goal "all xss,m,n(all n,m Real(xss n m) -> m<=n ->
 RealSum Zero(n*n)([k]xss(cL k)(cR k))+
 ~(RealSum Zero(m*m)([k]xss(cL k)(cR k)))===
 RealSum Zero(n*n)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0]))")
(assume "xss" "m" "n" "Rxss" "m<=n")
(simpreal "RealSumZeroMinusMod")
(use "RealEqTrans"
     (pt "RealSum Zero(m*m)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])+
          RealSum(m*m)(n*n--m*m)
          ([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])"))
;; 6,7
(simpreal
 (pf "RealSum Zero(m*m)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])===0"))
;; 8,9
(simpreal "RealZeroPlus")
(use "RealSumCompat")
(assume "l" "m*m<=l" "l<=n*n")
(bpe-ng)
(simp (pf "m<=cL l max cR l"))
(use "RealEqRefl")
(autoreal)
;; ?^17:m<=cL l max cR l
(use "LeSquareIdToLeIdMaxCodeLR")
(use "m*m<=l")
(autoreal)
;; ?^9:RealSum Zero(m*m)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])===0
(use "RealEqTrans"
     (pt "RealSum Zero(m*m)([k][if False (xss(cL k)(cR k)) 0])"))
(use "RealSumCompat")
(assume "l" "Useless" "l<m*m")
(ng #t)
(simp (pf "m<=cL l max cR l -> F"))
(use "RealEqRefl")
(use "RealRat")
(assume "m<=cL l max cR l")
(assert "m*m<=l")
(use "LeIdMaxCodeLRToLeSquareId")
(use "m<=cL l max cR l")
(assume "m*m<=l")
(assert "l<l")
(use "NatLtLeTrans" (pt "m*m"))
(use "l<m*m")
(use "m*m<=l")
(assume "Absurd")
(use "Absurd")
;; 20:RealSum Zero(m*m)([k][if False (xss(cL k)(cR k)) 0])===0
(ng #t)
(use "RealSumZeros")
(assume "l")
(use "RealEqRefl")
(use "RealRat")
;; ?^7:RealSum Zero(m*m)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])+
;;     RealSum(m*m)(n*n--m*m)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])===
;;     RealSum Zero(n*n)([k][if (m<=cL k max cR k) (xss(cL k)(cR k)) 0])
(use "RealSumZeroSplitMod")
(assume "l")
(autoreal)
(use "NatLeMonTimes")
(use "m<=n")
(use "m<=n")
(use "NatLeMonTimes")
(use "m<=n")
(use "m<=n")
;; 4
(assume "l")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSumMinusSquareMod")

;; 2023-02-03.

;; By the properties of the root based pair coding we have

;; ----      ----------------
;;  \ |      |              | 
;;   \|      |              | 
;;       sub |              |
;;           |              |
;;           ----           |
;;              |           |
;;              -------------

;; This follows from
;; (pp "NatLtPlusToLtMax")
;; all n,l,i,j(l+l<=n -> n<i+j -> l<i max j)

;; Clearer in RealLeSumPlusMax, with xss and without abs
;; (pp "RealLeSumPlusMax")
;; all xss,n,m(
;;  m+m<=n -> 
;;  all n0,m0 0<<=xss n0 m0 -> 
;;  RealSum Zero(n*n)([k][if (n<cL k+cR k) (xss(cL k)(cR k)) 0])<<=
;;  RealSum Zero(n*n)([k][if (m<cL k max cR k) (xss(cL k)(cR k)) 0]))

;; 2023-02-17.  Plan.

;; 1.  The product ZStar of the partial sums (RealSum Zero n xs) and
;; (RealSum Zero n ys) is (RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))).
;; This is

;; (pp "RealSumTimes")
;; all xs,ys(
;;  all n Real(xs n) -> 
;;  all n Real(ys n) -> 
;;  all n 
;;   RealSum Zero n xs*RealSum Zero n ys===
;;   RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))

;; 2.  Since ([n]RealSum Zero n xs) and ([n]RealSum Zero n ys)
;; converge with limit x and y, their product (i.e., ZStar) converges
;; with limit x*y

;; RealConvLimZStar
(set-goal "all xs,ys,x,y,M,N,p,q,K(
 all n Real(xs n) ->
 all n Real(ys n) ->
 Real x -> 
 Real y -> 
 RealConvLim([n]RealSum Zero n xs)x M ->
 RealConvLim([n]RealSum Zero n ys)y N -> 
 all n abs(RealSum Zero n xs)<<=2**p -> 
 all n abs(RealSum Zero n ys)<<=2**q -> 
 all r K r=N(p+r+1)max M(q+r+1) -> 
 RealConvLim([n]RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))(x*y)K)")
(assume "xs" "ys" "x" "y" "M" "N" "p" "q" "K" "Rxs" "Rys" "Rx" "Ry"
        "CxsxM" "CysyN" "xsBd" "ysBd" "KDef")
(use "RealConvLimCompat"
 (pt "[n]RealSum Zero n xs*RealSum Zero n ys") (pt "x*y") (pt "K"))
;; 3-6
(assume "n")
(bpe-ng #t)
(use "RealSumTimes")
(use "Rxs")
(use "Rys")
;; 4
(use "RealEqRefl")
(autoreal)
;; 5
(assume "p0")
(use "Truth")
;; ?^6:RealConvLim([n]RealSum Zero n xs*RealSum Zero n ys)(x*y)K
(use-with
 "RealConvLimTimesSym"
 (pt "([n]RealSum Zero n xs)") (pt "x") (pt "M")
 (pt "([n]RealSum Zero n ys)") (pt "y") (pt "N")
 (pt "p") (pt "q") (pt "K") "CxsxM" "CysyN"  "xsBd" "ysBd" "KDef")
;; Proof finished.
;; (cp)
(save "RealConvLimZStar")

;; 3.  The upper triangles
;; (RealSum Zero(n*n)([k][if (n<cL k+cR k) (xs(cL k)*ys(cR k)) 0]))
;; (i.e., ZStar_n+ ~(Z_n)) converge with limit 0 and modulus 2*K r

;; 2023-02-18

;; New attempt for RealUpperTriangLimZeroAux, where the abbreviations
;; xs0 n*ys0 n are used for better readability

;; RealUpperTriangLimZeroAux
(set-goal "all xs,ys,xs0,M,ys0,N,p,q,K(
 all n Real(xs n) -> 
 all n Real(ys n) -> 
 all n xs0 n===RealSum Zero n([i]abs(xs i)) -> 
 all n ys0 n===RealSum Zero n([j]abs(ys j)) -> 
 RealCauchy xs0 M -> 
 RealCauchy ys0 N -> 
 all n xs0 n<<=2**p -> 
 all n ys0 n<<=2**q -> 
 all r K r=N(p+r+1)max M(q+r+1) ->
 all n,r(K r<=n ->
 abs(xs0 n*ys0 n+ ~(xs0(K r)*ys0(K r)))<<=(1#2**r)))")
(assume "xs" "ys" "xs0" "M" "ys0" "N" "p" "q" "K" "Rxs" "Rys" "xs0Def" "ys0Def"
        "Cxs0M" "Cys0N" "xs0Bd" "ys0Bd" "KDef" "n" "r" "Kr<=n")
;; ?^2:abs(xs0 n*ys0 n+ ~(xs0(K r)*ys0(K r)))<<=(1#2**r)
(inst-with-to "RCauchyElim" (pt "[n]xs0 n*ys0 n") (pt "K") "Inst1")
(use "Inst1")
(drop "Inst1")
(inst-with-to "RealCauchyToRCauchy" (pt "[n]xs0 n*ys0 n") (pt "K") "Inst2")
(use "Inst2")
(drop "Inst2")
(use
"RealCauchyBdTimesCor" (pt "xs") (pt "ys") (pt "M") (pt "N") (pt "p") (pt "q"))
(auto)
;; Proof finished.
;; (cp)
(save "RealUpperTriangLimZeroAux")

;; We prove the left estimate from (pp "RealSquareMinusLowTriangEqUp")

;; 2023-09-21.  Restoration of the old RealLeAbsMinusZStarZMinusPStar
;; from librseq9.scm.  Need (n<=cL k+cR k) in the conclusion, instead
;; of (n<cL k+cR k)

;; RealLeAbsMinusZStarZMinusPStar
(set-goal "all xs,ys,n(all n Real(xs n) -> all n Real(ys n) ->
abs(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+
~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])))<<=
RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0]))")
(assume "xs" "ys" "n" "Rxs" "Rys")
;; ?^2:abs(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ 
;;         ~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])))<<=
;;     RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])

;; (pp "RealSquareMinusLowTriangEqUp")
 ;; RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ 
 ;; ~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0]))===
 ;; RealSum Zero(n*n)([k][if (n<=cL k+cR k) (xs(cL k)*ys(cR k)) 0]))
;; This now fits
;;  ;; RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ 
;;  ;; ~(RealSum Zero(n*n)([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0]))===
;; ;; RealSum Zero(n*n)([k][if (n<cL k+cR k) (xs(cL k)*ys(cR k)) 0]))

(simpreal "RealSquareMinusLowTriangEqUp")
;; 3-5
(simpreal "<-"
 (pf "RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k)*ys(cR k))) 0])===
 RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])"))
;; ?^8:abs(RealSum Zero(n*n)([k][if (n<=cL k+cR k) (xs(cL k)*ys(cR k)) 0]))<<=
;;     RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k)*ys(cR k))) 0])
;; ?^8:abs(RealSum Zero(n*n)([k][if (n<=cL k+cR k) (xs(cL k)*ys(cR k)) 0]))<<=
;;     RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k)*ys(cR k))) 0])
;; 6,7
;; ?^6:abs(RealSum Zero(n*n)([k][if (n<=cL k+cR k) (xs(cL k)*ys(cR k)) 0]))<<=
;;     RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k)*ys(cR k))) 0])
(simpreal
(pf "RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k)*ys(cR k))) 0])===
     RealSum Zero(n*n)([k]abs[if (n<=cL k+cR k) (xs(cL k)*ys(cR k)) 0])"))
;; 8,9
(use "RealLeAbsSum")
(assume "n0")
(autoreal)
;; 9
(use "RealSumCompat")
(assume "m" "Useless" "m<n+n")
(bpe-ng #t)
(simpreal "RealAbsIf")
(ng #t)
(use "RealEqRefl")
(autoreal)
;; 7
(use "RealSumCompat")
(assume "m" "Useless" "m<n+n")
(bpe-ng #t)
(simpreal "RealAbsTimes")
(use "RealEqRefl")
(autoreal)
;; 5
(use "Rys")
;; 4
(use "Rxs")
;; Proof finished.
;; (cp)
(save "RealLeAbsMinusZStarZMinusPStar")

;; End of changes 2023-09-21

;; 2023-09-21.  Restoration of the old RealUpperTriangLeMinusSquare
;; from librseq9.scm.  Need <= instead of < twice

;; RealUpperTriangLeMinusSquare
(set-goal "all xs,ys,m,n(
     all n Real(xs n) -> 
     all n Real(ys n) -> 
     m+m<=n -> 
     RealSum Zero(n*n)
     ([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])<<=
     RealSum Zero(n*n)
     ([k][if (m<=cL k max cR k) (abs(xs(cL k))*abs(ys(cR k))) 0]))")
(assume "xs" "ys" "m" "n" "Rxs" "Rys" "2m<=n")
(use "RealLeMonSum")
(assume "m0" "Useless" "m0<=n*n")
(bpe-ng #t)
(use "RealIfImpToLe")
(simpreal "<-" "RealAbsTimes")
(use "RealLeZeroAbs")
(autoreal)
(use "NatLePlusToLeMax")
(use "2m<=n")
;; Proof finished.
;; (cp)
(save "RealUpperTriangLeMinusSquare")

;; End of restoration 2023-09-21

;; 4.  The Lower triangles
;; (RealSum Zero(n*n)([k][if (cL k+cR k<=n) (xs(cL k)*ys(cR k)) 0]))
;; (i.e., Z_n) converge with limit x*y.

;; 2023-09-21.  Restoration of RealUpperTriangLimZero from librseq9.scm
;; because this is what is needed below

;; RealUpperTriangLimZero
(set-goal "all xs,ys,xs0,M,ys0,N,p,q,K0(
     all n Real(xs n) -> 
     all n Real(ys n) -> 
     all n xs0 n===RealSum Zero n([i]abs(xs i)) -> 
     all n ys0 n===RealSum Zero n([j]abs(ys j)) -> 
     RealCauchy xs0 M -> 
     RealCauchy ys0 N -> 
     all n xs0 n<<=2**p -> 
     all n ys0 n<<=2**q -> 
     all r K0 r=N(p+r+1)max M(q+r+1) -> 
     all r,n(K0 r+K0 r<=n ->
     abs(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ 
         ~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])))<<=
     (1#2**r)))")
(assume "xs" "ys" "xs0" "M" "ys0" "N" "p" "q" "K0"
"Rxs" "Rys" "xs0Def" "ys0Def" "Cxs0M" "Cys0N" "xs0Bd" "ys0Bd" "K0Def"
"r" "n" "2K0Bd")
;; First apply Llft
(use "RealLeTrans"
  (pt "RealSum Zero(n*n)
     ([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])"))
;; 3,4
;; ?^3:abs(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ 
;;         ~(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])))<<=
;;     RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])

(use "RealLeAbsMinusZStarZMinusPStar")
(use "Rxs")
(use "Rys")
;; 4
;; Next apply Lmid
(use "RealLeTrans"
  (pt "RealSum Zero(n*n)
     ([k][if (K0 r<=cL k max cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])"))
;; 7,8
;; ?^7:RealSum Zero(n*n)([k][if (n<=cL k+cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])<<=
;;     RealSum Zero(n*n)
;;     ([k][if (K0 r<=cL k max cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])
(use "RealUpperTriangLeMinusSquare")
(use "Rxs")
(use "Rys")
(use "2K0Bd")
;; ?^8:RealSum Zero(n*n)
;;     ([k][if (K0 r<=cL k max cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])<<=
;;     (1#2**r)
;; Finally use Lrht
(use "RealLeTrans" (pt "abs(xs0 n*ys0 n+ ~(xs0(K0 r)*ys0(K0 r)))"))
;; 12,13
(get 13)
(use "RealUpperTriangLimZeroAux"
(pt "xs") (pt "ys") (pt "M") (pt "N") (pt "p") (pt "q"))
(use "Rxs")
(use "Rys")
(use "xs0Def")
(use "ys0Def")
(use "Cxs0M")
(use "Cys0N")
(use "xs0Bd")
(use "ys0Bd")
(use "K0Def")
(use "NatLeTrans" (pt "K0 r+K0 r"))
(use "Truth")
(use "2K0Bd")
;; ?^12:RealSum Zero(n*n)
;;      ([k][if (K0 r<=cL k max cR k) (abs(xs(cL k))*abs(ys(cR k))) 0])<<=
;;      abs(xs0 n*ys0 n+ ~(xs0(K0 r)*ys0(K0 r)))
(inst-with-to
 "RealSumMinusSquareMod"
 (pt "[i,j]abs(xs i)*abs(ys j)")
 "Inst")
(bpe-ng "Inst")
(simpreal "<-" "Inst")
(drop "Inst")
(simpreal "xs0Def")
(simpreal "ys0Def")
(simpreal "RealSumTimes")
(bpe-ng #t)
(simpreal "xs0Def")
(simpreal "ys0Def")
(simpreal "RealSumTimes")
(bpe-ng #t)
(use "RealLeIdAbs")
(autoreal)
(assume "n0")
(autoreal)
(assume "n0")
(autoreal)
(assume "n0")
(autoreal)
(assume "n0")
(autoreal)
;; 31
(use  "NatLeTrans" (pt "K0 r+K0 r"))
(use "Truth")
(use "2K0Bd")
;; 30
(assume "n0" "m0")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealUpperTriangLimZero")

;; Finally we combine RealConvLimZStar and RealUpperTriangLimZero

;; 2023-09-21
;; Yet another change of RealCauchyProdLim.  For RealCauchyProdLimAbs we
;; need what was in librseq9.scm, with n+1 for n and there also with
;; (cL k+cR k<n+1) replaced by (cL k+cR k<=n).  Does the proof in
;; librseq9.scm still go through in the present setting?  Try:

;; 2023-09-26.

;; Superfluous assumptions Real x Real y and also all n Real(xs0 n)
;; all n Real(ys0 n) in CauchyProdLim removed.  Renamed into
;; RealCauchyProdLim

;; RealCauchyProdLim
(set-goal "all xs,ys,x,y,M,N,p,q,K,xs0,ys0,M0,N0,p0,q0,K0(
     all n Real(xs n) -> 
     all n Real(ys n) -> 
     RealConvLim([n]RealSum Zero n xs)x M -> 
     RealConvLim([n]RealSum Zero n ys)y N -> 
     all n abs(RealSum Zero n xs)<<=2**p -> 
     all n abs(RealSum Zero n ys)<<=2**q -> 
     all r K r=N(p+r+1)max M(q+r+1) -> 
     all n xs0 n===RealSum Zero n([i]abs(xs i)) -> 
     all n ys0 n===RealSum Zero n([j]abs(ys j)) -> 
     RealCauchy xs0 M0 -> 
     RealCauchy ys0 N0 -> 
     all n xs0 n<<=2**p0 -> 
     all n ys0 n<<=2**q0 -> 
     all r K0 r=N0(p0+r+1)max M0(q0+r+1) -> 
     all r,n(
     (K0(PosS r)+K0(PosS r))max K(PosS r)<=n ->
     abs((RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0]))+
         ~(x*y))<<=(1#2**r)))")
(assume "xs" "ys" "x" "y" "M" "N" "p" "q" "K"
"xs0" "ys0" "M0" "N0" "p0" "q0" "K0"
"Rxs" "Rys" "CxsxM" "CysyN" "xsBd" "ysBd" "KDef"
"xs0Def" "ys0Def" "Cxs0M0" "Cys0N0" "xs0Bd" "ys0Bd" "K0Def"
"r" "n" "nBd")
(simpreal
 (pf "RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])===
      RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])+
      ~(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))+
      RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))"))
;; 3,4
(simpreal "<-" "RealPlusAssoc")
(use "RealLeTrans"
 (pt "abs(RealSum Zero(n*n)([k][if (cL k+cR k<n) (xs(cL k)*ys(cR k)) 0])+ 
        ~(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))))+
      abs(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ ~(x*y))"))
;; 9,10
(use "RealLeAbsPlus")
(autoreal)
;; 10
(simpreal (pf "(1#2**r)===RealPlus(1#2**PosS r)(1#2**PosS r)"))
;; 13,14
(use "RealLeMonPlusTwo")
;; 15,16
(simpreal "RealAbsPlusUMinus")
(use "RealUpperTriangLimZero"
  (pt "xs0") (pt "M0") (pt "ys0") (pt "N0") (pt "p0") (pt "q0") (pt "K0"))
(auto)
(use "NatLeTrans" (pt "(K0(PosS r)+K0(PosS r))max K(PosS r)"))
(use "NatMaxUB1")
(use "nBd")
(autoreal)
;; 16
(assert "RealConvLim([n]RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))(x*y)K")
(use "RealConvLimZStar" (pt "M") (pt "N") (pt "p") (pt "q"))
(auto)
;; ?^36:Real x
(use "RealConvLimElim2" (pt "[n]RealSum Zero n xs") (pt "M"))
(use "CxsxM")
;; ?^37:Real y
(use "RealConvLimElim2" (pt "[n]RealSum Zero n ys") (pt "N"))
(use "CysyN")
(auto)
;; Assertion proved
(assume "Assertion1")
(assert "RConvLim([n]RealSum Zero(n*n)([k]xs(cL k)*ys(cR k)))(x*y)K")
(use "RealConvLimToRConvLim")
(use "Assertion1")
;; Assertion proved
(assume "Assertion2")
;; ?^49:abs(RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))+ ~(x*y))<<=(1#2**PosS r)
(use-with "RConvLimElim"
 (pt "[n]RealSum Zero(n*n)([k]xs(cL k)*ys(cR k))") (pt "x*y") (pt "K")
"?" (pt "PosS r") (pt "n") "?")
(use "Assertion2")
(use "NatLeTrans" (pt "(K0(PosS r)+K0(PosS r))max K(PosS r)"))
(use "NatMaxUB2")
(use "nBd")
;; ?^14:(1#2**r)===RealPlus(1#2**PosS r)(1#2**PosS r)
(use "RealEqSym")
(use "RealPlusHalfExpPosS")
;; 8
(autoreal)
;; 4
(simpreal "RealEqvPlusMinus")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealCauchyProdLim")

;; End of changes 2023-09-26
;; End of changes 2023-09-21

;; We show that the lower triangles w.r.t. absolute values converge to
;; the product ot the limits of the two series of absolute values.

;; RealCauchyProdLimAbs
(set-goal "all xs,ys,x,y,M,N,p,q,K,xs0,ys0,M0,N0,p0,q0,K0(
 all n Real(xs n) -> 
 all n Real(ys n) -> 
 RealConvLim([n]RealSum Zero n([i]abs(xs i)))x M -> 
 RealConvLim([n]RealSum Zero n([j]abs(ys j)))y N -> 
 all n RealSum Zero n([i]abs(xs i))<<=2**p -> 
 all n RealSum Zero n([j]abs(ys j))<<=2**q -> 
 all r K r=N(p+r+1)max M(q+r+1) -> 
 all n xs0 n===RealSum Zero n([i]abs(xs i)) -> 
 all n ys0 n===RealSum Zero n([j]abs(ys j)) -> 
 RealCauchy xs0 M0 -> 
 RealCauchy ys0 N0 -> 
 all n xs0 n<<=2**p0 -> 
 all n ys0 n<<=2**q0 -> 
 all r K0 r=N0(p0+r+1)max M0(q0+r+1) -> 
 RSerConvLim
 ([m]
    RealSum Zero((m+1)*(m+1))
    ([k][if (cL k+cR k=m) (abs(xs(cL k))*abs(ys(cR k))) 0]))(x*y)
 ([r](K0(PosS r)+K0(PosS r))max K(PosS r)))")
(assume "xs" "ys" "x" "y" "M" "N" "p" "q" "K"
"xs0" "ys0" "M0" "N0" "p0" "q0" "K0"
"Rxs" "Rys" "CxsxM" "CysyN" "xsBd" "ysBd" "KDef"
"xs0Def" "ys0Def" "Cxs0M0" "Cys0N0" "xs0Bd" "ys0Bd" "K0Def")
(intro 0)
(bpe-ng #t)
(assume "r" "n" "nBd")
(simpreal
 (pf "cRSum Zero(Succ n)
    ([m]
      RealSum Zero((m+1)*(m+1))
      ([k][if (cL k+cR k=m) (abs(xs(cL k))*abs(ys(cR k))) 0]))===
    RealSum Zero((n+1)*(n+1))
    ([k][if (cL k+cR k<=n) (abs(xs(cL k))*abs(ys(cR k))) 0])"))
(get 7)
(simp "RSumExFree")
(use-with
 "RealSumDiags"
 (pt "[i]abs(xs i)")
 (pt "[j]abs(ys j)")
 "?" "?" (pt "n"))
;; 9,10
(bpe-ng #t)
(assume "n0")
(autoreal)
;; 10
(bpe-ng #t)
(assume "n0")
(autoreal)
;; ?^6:abs(RealSum Zero((n+1)*(n+1))
;;         ([k][if (cL k+cR k<=n) (abs(xs(cL k))*abs(ys(cR k))) 0])+ 
;;         ~(x*y))<<=
;;     (1#2**r)
(simpreal (pf "RealSum Zero((n+1)*(n+1))
        ([k][if (cL k+cR k<=n) (abs(xs(cL k))*abs(ys(cR k))) 0])===
 RealSum Zero((n+1)*(n+1))
        ([k][if (cL k+cR k<n+1) (abs(xs(cL k))*abs(ys(cR k))) 0])"))
;; ?^15:abs(RealSum Zero((n+1)*(n+1))
;;          ([k][if (cL k+cR k<n+1) (abs(xs(cL k))*abs(ys(cR k))) 0])+ 
;;          ~(x*y))<<=
;;      (1#2**r)
(use-with
 "RealCauchyProdLim"
 (pt "[i]abs(xs i)") (pt "[j]abs(ys j)") (pt "x") (pt "y") (pt "M") (pt "N")
 (pt "p") (pt "q") (pt "K")
 (pt "xs0") (pt "ys0")  (pt "M0") (pt "N0") (pt "p0") (pt "q0") (pt "K0")
 "?" "?" "CxsxM" "CysyN"
 "?" "?" "?" "?" "?" "?" "?" "?" "?" "?" (pt "r") (pt "n+1") "?")
;; 17-29
(assume "n0")
(autoreal)
;; 18
(assume "n0")
(autoreal)
;; 19
(assume "n0")
(simpreal (pf "abs(RealSum Zero n0([i]abs(xs i)))===
                   RealSum Zero n0([i]abs(xs i))"))
(use "xsBd")
(use "RealEqAbsId")
(simpreal "<-" (pf "RealSum Zero n0([n]0)===0"))
;; 36,37
(use "RealLeMonSum")
(bpe-ng #t)
(assume "m" "Useless1" "Useless2")
(use "RealLeZeroAbs")
(autoreal)
;; 37
(use "RealSumZeros")
(assume "n1")
(use "RatEqvToRealEq")
(use "Truth")
;; 20 similar to 19
(assume "n0")
(simpreal (pf "abs(RealSum Zero n0([i]abs(ys i)))===
                   RealSum Zero n0([i]abs(ys i))"))
(use "ysBd")
(use "RealEqAbsId")
(simpreal "<-" (pf "RealSum Zero n0([n]0)===0"))
;; 49,50
(use "RealLeMonSum")
(bpe-ng #t)
(assume "m" "Useless1" "Useless2")
(use "RealLeZeroAbs")
(autoreal)
(use "RealSumZeros")
(assume "n1")
(use "RatEqvToRealEq")
(use "Truth")
;; 21
(use "KDef")
;; 22
(assume "n0")
(bpe-ng #t)
(use "xs0Def")
;; 23
(bpe-ng #t)
(use "ys0Def")
;; 24
(use "Cxs0M0")
;; 25
(use "Cys0N0")
;; 26
(use "xs0Bd")
;; 27
(use "ys0Bd")
;; 28
(use "K0Def")
;; 29
(use "NatLeTrans" (pt "n"))
(use "nBd")
(use "Truth")
;; ?^16:RealSum Zero((n+1)*(n+1))
;;      ([k][if (cL k+cR k<=n) (abs(xs(cL k))*abs(ys(cR k))) 0])===
;;      RealSum Zero((n+1)*(n+1))
;;      ([k][if (cL k+cR k<n+1) (abs(xs(cL k))*abs(ys(cR k))) 0])
(use "RealSumCompat")
(assume "l" "Useless1" "Useless2")
(bpe-ng #t)
(simp (pf "(cL l+cR l<=n)=(cL l+cR l<n+1)"))
(use "RealEqRefl")
(autoreal)
;; ?^67:(cL l+cR l<=n)=(cL l+cR l<n+1)
(use "BooleAeqToEq")
(use "NatLeToLtSucc")
(use "NatLtSuccToLe")
;; Proof finished.
;; (cp)
(save "RealCauchyProdLimAbs")

;; 2023-05-12.  Proof of the functional equation of the exponential
;; function.  We use that convergent series with the same elements
;; have equal limits.

;; (pp "RealConvLimEq")
;; all x,y,xs,ys,M,N(
;;  all n xs n===ys n -> RealConvLim xs x M -> RealConvLim ys y N -> x===y)

;; IntTimesChoosePosF
(set-goal "all n,m(m<=n -> IntTimes(Choose n m)(PosF(n--m))*PosF m=PosF n)")
(assume "n" "m" "m<=n")
(simp "<-" "IntPNatToPosEqNatToInt")
(simp "IntTimes2CompRule")
(simp "<-" "NatPosExFree")
(use "PosTimesChoosePosF")
(use "m<=n")
;; ?^4:Zero<Choose n m
(use "NatLeToLtZeroChoose")
(use "m<=n")
;; Proof finished.
;; (cp)
(save "IntTimesChoosePosF")

;; RealTimesChoosePosF
(set-goal "all n,m(m<=n -> RealTimes(Choose n m)(PosF(n--m))*PosF m===PosF n)")
(assume "n" "m" "m<=n")
(use "RealSeqEqToEq" (pt "Zero"))
(autoreal)
(assume "n0" "Useless")
(ng #t)
(use "IntTimesChoosePosF")
(use "m<=n")
;; Proof finished.
;; (cp)
(save "RealTimesChoosePosF")

;; RatChoosePosF
(set-goal "all n,m(m<=n -> Choose n m==PosF n*(1#PosF(n--m))*(1#PosF m))")
(assume "n" "m" "m<=n")
(simp "<-" "IntPNatToPosEqNatToInt")
(simp "<-" "NatPosExFree")
(use "PosTimesChoosePosF")
(use "m<=n")
;; ?^4:Zero<Choose n m
(use "NatLeToLtZeroChoose")
(use "m<=n")
;; Proof finished.
;; (cp)
(save "RatChoosePosF")

;; Need to relate RealSerConvLim with RealConvLim

;; RSerConvLimToRConvLimSum
(set-goal "all xs,x,M(
 RSerConvLim xs x M -> RConvLim([n]cRSum Zero(Succ n)xs)x M)")
(assume "xs" "x" "M" "CxsxM")
(intro 0)
(ng #t)
(assume "p" "n" "nBd")
(use "RSerConvLimElim" (pt "M"))
(use "CxsxM")
(use "nBd")
;; Proof finished.
;; (cp)
(save "RSerConvLimToRConvLimSum")

;; RealSerConvLimToRealConvLimSum
(set-goal "all xs,x,M(
 RealSerConvLim xs x M -> RealConvLim([n]cRSum Zero(Succ n)xs)x M)")
(assume "xs" "x" "M" "CxsxM")

(assert "Real x")
(use "RealSerConvLimToReal" (pt "xs") (pt "M"))
(use "CxsxM")
(assume "Rx")

(assert "all n Real(xs n)")
(use "RealSerConvLimToReals" (pt "x") (pt "M"))
(use "CxsxM")
(assume "Rxs")
(intro 0)
(ng #t)
(assume "n")
(simp "RSumExFree")
(autoreal)

;; ?^13:Mon M
(use "RealSerConvLimToMon" (pt "xs") (pt "x"))
(use "CxsxM")

;; ?^14:RConvLim([n]cRSum Zero(Succ n)xs)x M
(use "RSerConvLimToRConvLimSum")
(use "RealSerConvLimToRSerConvLim")
(use "CxsxM")
;; Proof finished.
;; (cp)
(save "RealSerConvLimToRealConvLimSum")

;; RConvLimSumToRSerConvLim
(set-goal "all xs,x,M(
 RConvLim([n]cRSum Zero(Succ n)xs)x M -> RSerConvLim xs x M)")
(assume "xs" "x" "M" "CxsxM")
(intro 0)
(assume "p" "n" "nBd")
(use-with "RConvLimElim" (pt "[n](cRSum Zero(Succ n)xs)") (pt "x")
	  (pt "M") "CxsxM" (pt "p") (pt "n") "nBd")
;; Proof finished.
;; (cp)
(save "RConvLimSumToRSerConvLim")

;; RealConvLimSumToRealSerConvLim
(set-goal "all xs,x,M(all n Real(xs n) ->
 RealConvLim([n]cRSum Zero(Succ n)xs)x M -> RealSerConvLim xs x M)")
(assume "xs" "x" "M" "Rxs" "CxsxM")
(intro 0)
;; 3-5
(use "Rxs")
;; 4
(use "RealConvLimElim2" (pt "[n]cRSum Zero(Succ n)xs") (pt "M"))
(use "CxsxM")
;; 5
(use "RealConvLimToMon" (pt "[n]cRSum Zero(Succ n)xs") (pt "x"))
(use "CxsxM")
;; 6
(use "RConvLimSumToRSerConvLim")
(use "RealConvLimToRConvLim")
(use "CxsxM")
;; Proof finished.
;; (cp)
(save "RealConvLimSumToRealSerConvLim")

;; RealSerConvLimEq
(set-goal "all x,y,xs,ys,M,N(
 all n xs n===ys n -> RealSerConvLim xs x M -> RealSerConvLim ys y N -> x===y)")
(assume "x" "y" "xs" "ys" "M" "N" "EqHyp" "xsConv" "ysConv")
(use "RealConvLimEq"
     (pt "[n]cRSum Zero(Succ n)xs") (pt "[n]cRSum Zero(Succ n)ys")
(pt "M") (pt "N"))
;; 3,4
(assume "n")
(bpe-ng #t)
(simp "RSumExFree")
(simp "RSumExFree")
(use "RealSumCompat")
(assume "l" "Useless1" "Useless2")
(use "EqHyp")
;; ?^4:RealConvLim([n]cRSum Zero(Succ n)xs)x M
(use "RealSerConvLimToRealConvLimSum")
(use "xsConv")
;; ?^5:RealConvLim([n]cRSum Zero(Succ n)ys)y N
(use "RealSerConvLimToRealConvLimSum")
(use "ysConv")
;; Proof finished.
;; (cp)
(save "RealSerConvLimEq")

;; We specialize RealCauchyProdLim to exponential functions

;; RealCauchyProdLimExp
(set-goal "all xs0,ys0,x,y,x0,M0,y0,N0,p0,q0,K0,xs1,ys1,M1,N1,p1,q1,K1(
 Real x ->
 Real y ->
 all n xs0 n===(1#PosF n)*x**n ->
 all n ys0 n===(1#PosF n)*y**n ->
 RealConvLim([n]RealSum Zero n xs0)x0 M0 -> 
 RealConvLim([n]RealSum Zero n ys0)y0 N0 -> 
 all n abs(RealSum Zero n xs0)<<=2**p0 -> 
 all n abs(RealSum Zero n ys0)<<=2**q0 -> 
 all r K0 r=N0(p0+r+1)max M0(q0+r+1) -> 
 all n xs1 n===RealSum Zero n([i]abs(xs0 i)) -> 
 all n ys1 n===RealSum Zero n([j]abs(ys0 j)) -> 
 RealCauchy xs1 M1 -> 
 RealCauchy ys1 N1 -> 
 all n xs1 n<<=2**p1 -> 
 all n ys1 n<<=2**q1 -> 
 all r K1 r=N1(p1+r+1)max M1(q1+r+1) -> 
 all r,n(
  (K1(PosS r)+K1(PosS r))max K0(PosS r)<=n -> 
  abs(RealSum Zero(Succ(n*n+n+n))
      ([k][if (cL k+cR k<=n) (xs0(cL k)*ys0(cR k)) 0])+
      ~(x0*y0))<<=
  (1#2**r)))")
(assume
 "xs0" "ys0" "x" "y" "x0" "M0" "y0" "N0" "p0" "q0" "K0"	"xs1" "ys1" "M1" "N1"
"p1" "q1" "K1" "Rx" "Ry" "xs0Def" "ys0Def" "Cxs0x0M0" "Cys0y0N0"
 "xs0Bd" "ys0Bd" "K0Def" "xs1Def" "ys1Def" "Cxs1M1" "Cys1N1"
 "xs1Bd" "ys1Bd" "K1Def" "r" "n" "nBd")
(assert "all n Real(xs0 n)")
(assume "n0")
(autoreal)
(assume "Rxs0")
(assert "all n Real(ys0 n)")
(assume "n0")
(autoreal)
(assume "Rys0")
(assert "(K1(PosS r)+K1(PosS r))max K0(PosS r)<=Succ n")
(use "NatLeTrans" (pt "n"))
(use "nBd")
(use "Truth")
(assume "SnBd")

;; (pp "RealCauchyProdLim")
(inst-with-to
 "RealCauchyProdLim"
 (pt "xs0") (pt "ys0") (pt "x0") (pt "y0") (pt "M0") (pt "N0")
 (pt "p0") (pt "q0") (pt "K0") (pt "xs1") (pt "ys1") (pt "M1") (pt "N1")
 (pt "p1") (pt "q1") (pt "K1") "Rxs0" "Rys0" "Cxs0x0M0" "Cys0y0N0"
 "xs0Bd" "ys0Bd" "K0Def" "xs1Def" "ys1Def"  "Cxs1M1" "Cys1N1"
 "xs1Bd" "ys1Bd" "K1Def" (pt "r") (pt "Succ n") "SnBd"
 "Inst")
(simpreal
 (pf "RealSum Zero(Succ(n*n+n+n))
      ([k][if (cL k+cR k<=n) (xs0(cL k)*ys0(cR k)) 0])===
      RealSum Zero(Succ n*Succ n)
      ([k][if (cL k+cR k<Succ n) (xs0(cL k)*ys0(cR k)) 0])"))
;; 18,19
(use "Inst")
;; 19
(simp (pf "Succ(n*n+n+n)=Succ n*Succ n"))
(use "RealSumCompat")
(assume "l" "Useless1" "Useless2")
(bpe-ng #t)
(simp (pf "(cL l+cR l<=n)=(cL l+cR l<Succ n)"))
(use "RealEqRefl")
(autoreal)
;; ?^26:(cL l+cR l<=n)=(cL l+cR l<Succ n)
(use "BooleAeqToEq")
(use "NatLeToLtSucc")
(use "NatLtSuccToLe")
;; ?^21:Succ(n*n+n+n)=Succ n*Succ n
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealCauchyProdLimExp")

;; (pp "RealCauchyProdLimExp")
;; (pp "RealSumDiags")
;; These two together prove the missing equation for the functional equation.

;; We reformulate RealBinom with factorials rather than the binomial
;; coefficients (Choose n m)

;; RealBinomPosF
(set-goal "all x,y(Real x -> Real y -> all n((1#PosF n)*(x+y)**n===
 RealSum Zero(Succ n)([m](1#PosF(n--m))*x**(n--m)*(1#PosF m)*y**m)))")
(assume "x" "y" "Rx" "Ry" "n")
(simpreal "RealBinom")
(simpreal "RealTimesSumDistr")
(use "RealSumCompat")
(bpe-ng #t)
(assume "l" "Useless" "l<=n")
;; ?^11:(1#PosF n)*(x**(n--l)*y**l*Choose n l)===
;;      (1#PosF(n--l))*x**(n--l)*(1#PosF l)*y**l
(simpreal "RealTimesAssoc")
(simpreal "RealTimesComm")
(simpreal "RealTimesAssoc")
(simpreal "RealTimesAssoc")
(use "RealTimesCompat")
(simpreal "RealTimesComm")
(simpreal (pf "(1#PosF(n--l))*x**(n--l)===x**(n--l)*(1#PosF(n--l))"))
(simpreal "<-" "RealTimesAssoc")
(use "RealTimesCompat")
(use "RealEqRefl")
(autoreal)
(use "RatEqvToRealEq")
;; ?^41:(Choose n l#PosF n)==(1#PosF(n--l)*PosF l)
(simp "RatChoosePosF")
(use "Truth")
(use "NatLtSuccToLe")
(use "l<=n")
(autoreal)
;; ?^33:(1#PosF(n--l))*x**(n--l)===x**(n--l)*(1#PosF(n--l))
(use "RealTimesComm")
(autoreal)
;; 28
(use "RealEqRefl")
(autoreal)
;; 8
(assume "n0")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealBinomPosF")

;; RealSumDiags says: The conditional sum of length (n+1)^2 of the
;; lower triangle equals the sum of length (n+1) of the conditional
;; sum of length (m+1)^2 of the diagonals.  The conditional sums have
;; many zeros.

;; NatFPlusLB
(set-goal "all m,n NatF m*Succ m**n<=NatF(m+n)")
(assume "m")
(ind)
(use "Truth")
(assume "n" "IH")
(simp "NatExp1CompRule")
(simp "NatPlus1CompRule")
(simp "NatF1CompRule")
(simp "NatTimesAssoc")
(use "NatLeMonTimes")
(use "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatFPlusLB")

;; RealTimesExpDivPosFAux
(set-goal "all x(
     Real x -> 
     all m,n 
      abs x**(m+n)*(1#PosF(m+n))<<=
      abs x**m*(1#PosF m)*(abs x**n*(1#NatToPos(Succ m**n))))")
(assume "x" "Rx" "m")
(ind)
;; 3,4
(ng #t)
(simpreal "RealTimesOne")
(use "RealLeRefl")
(autoreal)
;; 4
(assume "n" "IH")
;; ?^9:abs x**(m+Succ n)*(1#PosF(m+Succ n))<<=
;;     abs x**m*(1#PosF m)*(abs x**Succ n*(1#NatToPos(Succ m**Succ n)))
(simpreal "RealExpPlus")
(simpreal "<-" "RealTimesAssoc")
(simpreal "<-" "RealTimesAssoc")
(use "RealLeMonTimesR")
(use "RealExpZeroLe")
(use "RealLeZeroAbs")
(use "Rx")
;; ?^21:abs x**Succ n*(1#PosF(m+Succ n))<<=
;;      (1#PosF m)*(abs x**Succ n*(1#NatToPos(Succ m**Succ n)))
(simpreal "RealTimesAssoc")
(simpreal (pf "(1#PosF m)*abs x**Succ n===abs x**Succ n*(1#PosF m)"))
(simpreal "<-" "RealTimesAssoc")
(use "RealLeMonTimesR")
(use "RealExpZeroLe")
(use "RealLeZeroAbs")
(use "Rx")
;; ?^35:(1#PosF(m+Succ n))<<=RealTimes(1#PosF m)(1#NatToPos(Succ m**Succ n))
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
;; ?^39:(1#PosF(m+Succ n))<=(1#PosF m)*(1#NatToPos(Succ m**Succ n))
(simp "RatTimes0CompRule")
(simp "IntTimes2RewRule")
(simp "RatLe0CompRule")
(simp "IntTimes2RewRule")
(simp "IntTimes2RewRule")
(simp "<-" "PosToNatToIntId")
(simp "<-" "PosToNatToIntId")
(use "NatLeToIntLe")
(simp "PosToNatLe")
;; ?^48:PosF m*NatToPos(Succ m**Succ n)<=PosF(m+Succ n)
(simp "<-" "NatFToPosF")
(simp "<-" "NatFToPosF")
(simp "<-" "NatToPosTimes")
(use "PosLeMonNatToPos")
;; ?^54:NatF m*Succ m**Succ n<=NatF(m+Succ n)
(use "NatFPlusLB")
;; ?^53:Zero<Succ m**Succ n
(use "NatLtLeTrans" (pt "Succ m**Zero"))
(use "Truth")
(use "NatLeMonExpR")
(use "Truth")
(use "Truth")
;; ?^52:Zero<NatF m
(use "NatLtZeroNatF")
;; ?^33:Real(1#NatToPos(Succ m**Succ n))
(autoreal)
;; ?^29:(1#PosF m)*abs x**Succ n===abs x**Succ n*(1#PosF m)
(use "RealTimesComm")
(autoreal)
;; Proof finshed.
;; (cp)
(save "RealTimesExpDivPosFAux")

;; End 2023-09-28
;; End 2023-09-27

;; 2023-09-27.  Modulus for the exponential function (or estimate of the rest)
;; (search-about "Real" "Sum" "Split")

;; RealSumZeroSplit
;; all xs(
;;  all n Real(xs n) -> 
;;  all m,l RealSum Zero m xs+RealSum m l xs===RealSum Zero(m+l)xs)

;; (search-about "Real" "Sum" "Distr")

;; RealTimesSumDistr
;; all x,xs(
;;  Real x -> 
;;  all n Real(xs n) -> all n,m x*RealSum n m xs===RealSum n m([l]x*xs l))

;; (search-about "Real" "Sum" "Shift")
;; (display-pconst "PosF")

(set-goal "all p,q (1#p)*(1#q)==(1#p*q)")
(assume "p" "q")
(use "Truth")
;; ok

(set-goal "all p,q,n ((1#p)*(1#q))**n==(1#p*q)**n")
(assume "p" "q" "n")
(use "Truth")
;; ok

;; Aim now: modulus for the exponential function (or estimate of the rest)

;; RealExpSerEstRest
(set-goal "all x(
 Real x -> 
 all m(
  abs x<<=(1#2)*Succ m -> 
  all l 
   RealSum Zero l([n]abs x**(m+n)*(1#PosF(m+n)))<<=abs x**m*(1#PosF m)*2))")
(assume "x" "Rx" "m" "Bd" "l")
(use "RealLeTrans"
     (pt "RealSum Zero l
          ([n]abs x**m*(1#PosF m)*(abs x**n*(1#NatToPos(Succ m**n))))"))
(use "RealLeMonSum")
(bpe-ng #t)
(assume "n" "Useless" "n<l")
(use "RealTimesExpDivPosFAux")
(use "Rx")
(inst-with-to
 "RealTimesSumDistr"
 (pt "abs x**m*(1#PosF m)") (pt "[n]abs x**n*(1#NatToPos(Succ m**n))")
 "Inst1")
(bpe-ng "Inst1")
(assert "Real(abs x**m*(1#PosF m))")
(autoreal)
(assume "RH1")
(assert "all n Real(abs x**n*(1#NatToPos(Succ m**n)))")
(assume "n")
(autoreal)
(assume "RH2")
(inst-with-to "Inst1" "RH1" "RH2" (pt "Zero") (pt "l") "Inst2")
(drop "Inst1" "RH1" "RH2")
(simpreal "<-" "Inst2")
;; ?^22:
;; abs x**m*(1#PosF m)*RealSum Zero l([n]abs x**n*(1#NatToPos(Succ m**n)))<<=
;; abs x**m*(1#PosF m)*2
(drop "Inst2")
(simpreal "<-" "RealTimesAssoc")
(simpreal "<-" "RealTimesAssoc")
(use "RealLeMonTimesR")
(use "RealExpZeroLe")
(use "RealLeZeroAbs")
(use "Rx")
;; ?^33:(1#PosF m)*RealSum Zero l([n]abs x**n*(1#NatToPos(Succ m**n)))<<=
;;      RealTimes(1#PosF m)2
(use "RealLeMonTimesR")
(use "RatLeToRealLe")
(use "Truth")
;; ?^37:RealSum Zero l([n]abs x**n*(1#NatToPos(Succ m**n)))<<=2
;; Here we need the geometric sum RealGeomSumEqvNoDivOneHalf

;; (pp "RealGeomSumEqvNoDivOneHalf")
;; all n,m (1#2)*RealSum n m([n0](1#2)**n0)===(1#2)**n*(1+ ~((1#2)**m))

(use "RealLeTrans" (pt "RealSum Zero l([n](1#2)**n)"))
;; 39,40
(use "RealLeMonSum")
(bpe-ng #t)
(assume "n" "Useless" "n<l")
;; ?^43:abs x**n*(1#NatToPos(Succ m**n))<<=(1#2)**n
(use "RealLeTrans" (pt "RealTimes(((1#2)*Succ m)**n)(1#NatToPos(Succ m**n))"))
;; 44,45
(use "RealLeMonTimes")
(use "RatLeToRealLe")
(use "Truth")
(simpreal "RatExpRealExp")
(use "RealLeMonExpBase")
(use "RealLeZeroAbs")
(use "Rx")
;; ?^51:abs x<<=(1#2)*Succ m
(use "Bd")
;; ?^45:RealTimes(((1#2)*Succ m)**n)(1#NatToPos(Succ m**n))<<=(1#2)**n
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
;; ?^54:((1#2)*Succ m)**n*(1#NatToPos(Succ m**n))<=(1#2)**n
(simp "NatToPosExp") ;new in pos.scm
(simp "<-" "RatExpNatOne") ;new in rat.scm
(simprat "RatTimesExp")
(use "RatLeMonExpBase")
;; ?^59:0<=(1#2)*Succ m*(1#NatToPos(Succ m))
(ng #t)
;; ?^61:0<=IntS m
(use "IntLeZeroIntS") ;new in int.scm
;; ?^60:(1#2)*Succ m*(1#NatToPos(Succ m))<=(1#2)
(simp "<-" "RatTimesAssoc")
(simprat "RatTimesInvNat") ;new in rat.scm
(use "Truth")
;; 56
(use "Truth")
;; ?^40:RealSum Zero l([n](1#2)**n)<<=2
(inst-with-to "RatSumRealSum" (pt "[n](1#2)**n") (pt "Zero") (pt "l") "Inst")
(bpe-ng "Inst")
(simpreal "<-" "Inst")
(drop "Inst")
(use "RatLeToRealLe")

;; (pp "RatGeomSumEqvNoDivOneHalf")
;; all n,m (1#2)*RatSum n m([n0](1#2)**n0)==(1#2)**n*(1+ ~((1#2)**m))

(use "RatLeTimesCancelL" (pt "(1#2)"))
(use "Truth")
(simprat "RatGeomSumEqvNoDivOneHalf")
(ng #t)
(use "RatLePlusCancelR" (pt "(1#2)**l"))
(simprat "RatEqvPlusMinus")
(use "RatLeTrans" (pt "RatPlus 1 0"))
(use "Truth")
(use "RatLeMonPlus")
(use "Truth")
;; ?^79:0<=(1#2)**l
(use "RatLeExpPosGen")
(use "Truth")
;; 31
(autoreal)
;; Proof finished.
;; (cp)
(save "RealExpSerEstRest")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; 2023-10-01

;; In nat.scm (Additions to nat.scm)

;; NatSum NatProd introduced.  Theorems NatSumCompat NatSumAssoc
;; NatLeMonSum NatSumComm NatPlusSum NatTimesSum NatTimesDoubleSum
;; (the Gauss trick for computing 1+2+...+n via multiplication)
;; NatProdCompat NatProdAssoc NatLeMonProd NatProdComm (Gauss trick
;; for products) NatTimesProd NatFProd (the factorial NatF is a
;; special case of NatProd) NatExpProd NatLeExpSquareNatF (n**n is a
;; lower bound for the square of the factorial)

;; Rename Faculty to Factorial

(add-program-constant "NatSum" (py "nat=>nat=>(nat=>nat)=>nat"))

(add-computation-rules
 "NatSum n Zero ns" "Zero"
 "NatSum n(Succ m)ns" "NatSum n m ns+ns(n+m)")

(set-totality-goal "NatSum")
(assert "all ns,n,m TotalNat(NatSum n m ns)")
(assume "ns" "n")
(ind)
;; 5,6
(ng #t)
(use "TotalVar")
;; 6
(assume "m" "IH")
(ng #t)
(use "NatPlusTotal")
(use "IH")
(use "TotalVar")
;; Assertion proved.
(assume "Assertion")
(fold-alltotal)
(assume "n")
(fold-alltotal)
(assume "m")
(fold-alltotal)
(assume "ns")
(use "Assertion")
;; Proof finished.
;; (cp)
(save-totality)

;; NatSumCompat
(set-goal "all ns,ms,n,m(all l(n<=l -> l<n+m -> ns l=ms l) ->
 NatSum n m ns=NatSum n m ms)")
(assume "ns" "ms" "n")
(ind)
;; 3,4
(assume "Useless")
(use "Truth")
;; 4
(assume "m" "IH" "EqHyp")
(ng #t)
(simp "<-" (pf "ns(n+m)=ms(n+m)"))
(simp "IH")
(use "Truth")
(assume "l" "n<=l" "l<n+m")
(use "EqHyp")
(use "n<=l")
(use "NatLtTrans" (pt "n+m"))
(use "l<n+m")
(use "Truth")
(use "EqHyp")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatSumCompat")

;; (search-about "Rat" "Sum" "Zero")
;; (pp "NatSum1CompRule")

;; NatSumAssoc
(set-goal "all ns,m ns Zero+NatSum Zero m([n]ns(n+1))=NatSum Zero(Succ m)ns")
(assume "ns")
(ind)
;; 3,4
(ng #t)
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simp "<-" "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatSumAssoc")

;; NatLeMonSum
(set-goal "all ns,ms,n,m(all l(n<=l -> l<n+m -> ns l<=ms l) ->
 NatSum n m ns<=NatSum n m ms)")
(assume "ns" "ms" "n")
(ind)
;; 3,4
(strip)
(use "Truth")
;; 4
(assume "m" "IH" "LeHyp")
(ng #t)
(use "NatLeMonPlus")
(use "IH")
(assume "l" "n<=l" "l<n+m")
(use "LeHyp")
(use "n<=l")
(use "NatLtTrans" (pt "n+m"))
(use "l<n+m")
(use "Truth")
(use "LeHyp")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatLeMonSum")

;; We prove that the order of a sum (indexed from 0) can be reverted.

;; NatSumComm
(set-goal "all ns,m NatSum Zero m ns=NatSum Zero m([n]ns(Pred(m--n)))")
(assume "ns")
(ind)
(use "Truth")
(assume "m" "IH")
(simp "NatSum1CompRule")
(simp "<-" "NatSumAssoc")
(bpe-ng #t)
(simp "NatPlusComm")
(ng #t)
(simp "IH")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatSumComm")

;; The Gauss trick for computing 1+2+...+n via multiplication.

;; NatPlusSum
(set-goal
 "all ns,ms,m NatSum Zero m ns+NatSum Zero m ms=NatSum Zero m([n]ns n+ms n)")
(assume "ns" "ms")
(ind)
(ng #t)
(use "Truth")
(assume "m" "IH")
(ng #t)
(simp "<-" "IH")
(use "NatLeAntiSym")
;; 9,10
(use "NatLeMonPlus")
(simp "<-" "NatPlusAssoc")
(simp "<-" "NatPlusAssoc")
(use "NatLeMonPlus")
(use "Truth")
(simp "NatPlusComm")
(use "Truth")
(use "Truth")
;; 10
(use "NatLeMonPlus")
(simp "<-" "NatPlusAssoc")
(simp "<-" "NatPlusAssoc")
(use "NatLeMonPlus")
(use "Truth")
(simp "NatPlusComm")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatPlusSum")

;; NatTimesSum
(set-goal "all n,m n*m=NatSum Zero m([n0]n)")
(assume "n")
(ind)
(use "Truth")
(assume "m" "IH")
(ng #t)
(simp "<-" "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatTimesSum")

;; Now we can prove the Gauss trick

;; NatTimesDoubleSum
(set-goal "all n (n+1)*n=NatSum Zero n Succ*2")
(assume "m")
(simp "NatTimesSum")
(ng #t)
(simp (pf "NatSum Zero m Succ+NatSum Zero m Succ=
           NatSum Zero m Succ+NatSum Zero m([n]Succ(Pred(m--n)))"))
;; 5,6
(get 6)
(inst-with-to "NatSumComm" (pt "Succ") (pt "m") "Inst")
(simp "<-" "Inst")
(use "Truth")
;; 5
(inst-with-to
 "NatPlusSum" (pt "Succ") (pt "[n]Succ(Pred(m--n))") (pt "m") "Inst")
(simp "Inst")
(drop "Inst")
(bpe-ng #t)
;; ?^14:NatSum Zero m([n]Succ m)=NatSum Zero m([n]Succ n+Succ(Pred(m--n)))
(use "NatSumCompat")
;; 15
(assume "n" "Useless" "n<m")
(bpe-ng #t)
(simp "NatSuccPred")
(ng #t)
(simp "NatPlusComm")
(simp "NatMinusPlusEq")
(use "Truth")
(use "NatLtToLe")
(use "n<m")
;; ?^19:Zero<m--n
(simp (pf "Zero=n--n"))
(use "NatLtMonMinusLeft")
(use "n<m")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatTimesDoubleSum")

;; NatProd introduced.

;; (remove-program-constant "NatProd")
(add-program-constant "NatProd" (py "nat=>nat=>(nat=>nat)=>nat"))

(add-computation-rules
 "NatProd n Zero ns" "Succ Zero"
"NatProd n(Succ m)ns" "NatProd n m ns*ns(n+m)")

(set-totality-goal "NatProd")
(assert "all ns,n,m TotalNat(NatProd n m ns)")
(assume "ns" "n")
(ind)
;; 5,6
(ng #t)
(use "TotalVar")
;; 6
(assume "m" "IH")
(ng #t)
(use "NatTimesTotal")
(use "IH")
(use "TotalVar")
;; Assertion proved.
(assume "Assertion")
(fold-alltotal)
(assume "n")
(fold-alltotal)
(assume "m")
(fold-alltotal)
(assume "ns")
(use "Assertion")
;; Proof finished.
;; (cp)
(save-totality)

;; NatProdCompat
(set-goal "all ns,ms,n,m(all l(n<=l -> l<n+m -> ns l=ms l) ->
 NatProd n m ns=NatProd n m ms)")
(assume "ns" "ms" "n")
(ind)
;; 3,4
(strip)
(use "Truth")
;; 4
(assume "m" "IH" "EqHyp")
(ng #t)
(simp "<-" (pf "ns(n+m)=ms(n+m)"))
(simp "IH")
(use "Truth")
(assume "l" "n<=l" "l<n+m")
(use "EqHyp")
(use "n<=l")
(use "NatLtTrans" (pt "n+m"))
(use "l<n+m")
(use "Truth")
(use "EqHyp")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatProdCompat")

;; NatProdAssoc
(set-goal "all ns,m ns Zero*NatProd Zero m([n]ns(n+1))=NatProd Zero(Succ m)ns")
(assume "ns")
(ind)
;; 3,4
(ng #t)
(use "Truth")
;; 4
(assume "m" "IH")
(ng #t)
(simp "<-" "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatProdAssoc")

;; NatLeMonProd
(set-goal "all ns,ms,n,m(all l(n<=l -> l<n+m -> ns l<=ms l) ->
 NatProd n m ns<=NatProd n m ms)")
(assume "ns" "ms" "n")
(ind)
;; 3,4
(strip)
(use "Truth")
;; 4
(assume "m" "IH" "LeHyp")
(ng #t)
(use "NatLeMonTimes")
(use "IH")
(assume "l" "n<=l" "l<n+m")
(use "LeHyp")
(use "n<=l")
(use "NatLtTrans" (pt "n+m"))
(use "l<n+m")
(use "Truth")
(use "LeHyp")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatLeMonProd")

;; We prove that the order of a product (indexed from 0) can be reverted.

;; NatProdComm
(set-goal "all ns,m NatProd Zero m ns=NatProd Zero m([n]ns(Pred(m--n)))")
(assume "ns")
(ind)
(use "Truth")
(assume "m" "IH")
(simp "NatProd1CompRule")
(simp "<-" "NatProdAssoc")
(bpe-ng #t)
(simp "NatTimesComm")
(ng #t)
(simp "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatProdComm")

;; We want to use the Gauss trick for products

;; NatTimesProd
(set-goal
 "all ns,ms,m NatProd Zero m ns*NatProd Zero m ms=NatProd Zero m([n]ns n*ms n)")
(assume "ns" "ms")
(ind)
(ng #t)
(use "Truth")
(assume "m" "IH")
(ng #t)
(simp "<-" "IH")
(use "NatLeAntiSym")
;; 9,10
(use "NatLeMonTimes")
(simp "<-" "NatTimesAssoc")
(simp "<-" "NatTimesAssoc")
(use "NatLeMonTimes")
(use "Truth")
(simp "NatTimesComm")
(use "Truth")
(use "Truth")
;; 10
(use "NatLeMonTimes")
(simp "<-" "NatTimesAssoc")
(simp "<-" "NatTimesAssoc")
(use "NatLeMonTimes")
(use "Truth")
(simp "NatTimesComm")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatTimesProd")

;; Using NatTimesProd we can use something like the Gauss trick
;; for products as well.  The following is implicitely used below.

;; (set-goal "all ns,m(NatProd Zero m ns*NatProd Zero m([n]ns(Pred(m--n)))=
;;  NatProd Zero m([n]ns n*ns(Pred(m--n))))")
;; (assume "ns" "m")
;; (simp "NatTimesProd")
;; (use "NatProdCompat")
;; (bpe-ng #t)
;; (strip)
;; (use "Truth")
;; ;; Proof finished.

;; The factorial NatF is a special case of NatProd

;; NatFProd
(set-goal "all n NatF n=NatProd Zero n Succ")
(ind)
(use "Truth")
(assume "n" "IH")
(ng #t)
(simp "<-" "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatFProd")

;; NatExpProd
(set-goal "all m,n m**n=NatProd Zero n([n0]m)")
(assume "m")
(ind)
(use "Truth")
(assume "n" "IH")
(ng #t)
(simp "<-" "IH")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatExpProd")

;; We prove that the exponential function n**n is a lower bound for
;; the square of the factorial

;; NatLeExpSquareNatF
(set-goal "all n n**n<=(NatF n)**2")
(assume "m")
(simp "NatFProd")
(simp "NatExpProd")
;; ?^4:NatProd Zero m([n]m)<=NatProd Zero m Succ**2
(ng #t)
(simp (pf "NatProd Zero m Succ*NatProd Zero m Succ=
           NatProd Zero m Succ*NatProd Zero m([n]Succ(Pred(m--n)))"))
;; 6,7
(get 7)
(inst-with-to "NatProdComm" (pt "Succ") (pt "m") "Inst")
(simp "<-" "Inst")
(use "Truth")
;; 6
(inst-with-to
 "NatTimesProd" (pt "Succ") (pt "[n]Succ(Pred(m--n))") (pt "m") "Inst")
(simp "Inst")
(drop "Inst")
(bpe-ng #t)
(use "NatLeMonProd")
(bpe-ng #t)
(assume "n" "Useless" "n<m")
(simp "NatSuccPred")
;; 19,20
;;   n<m:n<Zero+m
;; -----------------------------------------------------------------------------
;; ?^19:m<=Succ n*(m--n)
(defnc "l" "m--Succ n")
(assert "m=Succ n+l")
(simp "lDef")
(simp "NatPlusComm")
(simp "NatMinusPlusEq")
(use "Truth")
(use "NatLtToSuccLe")
(use "n<m")
;; Assertion proved.
(assume "mEq")
(simp "mEq")
(simp "NatPlusComm")
(simp "<-" "NatPlusMinusAssoc")
(ng #t)
(use "Truth")
(use "Truth")
;; ?^20:Zero<m--n
(simp (pf "Zero=n--n"))
(use "NatLtMonMinusLeft")
(use "n<m")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatLeExpSquareNatF")

;; End of additions to nat.scm

;; 2023-10-06

;; In nat.scm (further extensions of nat.scm)

;; Need
;; NatLeToLeSquares
(set-goal "all n,m(n<=m -> n*n<=m*m)")
(assume "n" "m" "n<=m")
(use-with "NatLeMonTimes" (pt "n") (pt "m") (pt "n") (pt "m") "n<=m"  "n<=m")
;; Proof finished.
;; (cp)
(save "NatLeToLeSquares")

;; NatLeSquaresToLe
(set-goal "all n,m(n*n<=m*m -> n<=m)")
(assume "n" "m" "LeH")
(use "NatNotLtToLe")
(assume "m<n")
(cut "m*m<n*n")
;; 5,6
(assume "LtH")
(assert "n*n<n*n")
(use "NatLeLtTrans" (pt "m*m"))
(use "LeH")
(use "LtH")
(assume "Absurd")
(use "Absurd")
;; ?^6:m*m<n*n
(assert "(m+1)*(m+1)<=n*n")
(use "NatLeToLeSquares")
(use "NatLtToSuccLe")
(use "m<n")
;; Assertion proved
(assume "Assertion")
(ng "Assertion")
(use "NatLtLeTrans" (pt "Succ(m*m+m+m)"))
;; 19,20
(use "NatLeToLtSucc")
(use "NatLeTrans" (pt "m*m+m"))
(use "Truth")
(use "Truth")
;; 20
(use "Assertion")
;; Proof finished.
;;(cp)
(save "NatLeSquaresToLe")

;; 2023-10-07
;; PosLeSquaresToLe
(set-goal "all p,q(p*p<=q*q -> p<=q)")
(assume "p" "q")
(simp "<-" "PosToNatLe")
(simp "<-" "PosToNatLe")
(simp "PosToNatTimes")
(simp "PosToNatTimes")
(use "NatLeSquaresToLe")
;; Proof finished.
;; (cp)
(save "PosLeSquaresToLe")

;; PosLeExpTwosToLe
(set-goal "all p,q(p**2<=q**2 -> p<=q)")
(assume "p" "q")
(ng #t)
(use "PosLeSquaresToLe")
;; Proof finished.
;; (cp)
(save "PosLeExpTwosToLe")

;; NatLeExpSquarePosF
(set-goal "all n n**n<=PosF n**2")
(assume "n")
(ng #t)
;; ?^3:n**n<=PosF n*PosF n
(simp "<-" "NatFToPosF")
(use "NatLeCases" (pt "Zero") (pt "n"))
(use "Truth")
;; 6
(assume "0<n")
(simp (pf "n**n=PosToNat(NatToPos(n**n))"))
(simp "PosToNatLe")
(simp "<-" "NatToPosTimes")
(use "PosLeMonNatToPos")
(use "NatLeTrans" (pt "NatF n**2"))
(use "NatLeExpSquareNatF")
(use "Truth")
(use "NatLtZeroNatF")
(use "NatLtZeroNatF")
(simp "PosToNatToPosId")
(use "Truth")
;; ?^19:Zero<n**n
(use "NatLtLeTrans" (pt "n**Succ Zero"))
(use "0<n")
(use "NatLeMonExpR")
(use "0<n")
(use "NatLtToSuccLe")
(use "0<n")
;; 7
(assume "0=n")
(simp "<-" "0=n")
(use "Truth")
;; Proof finished.
;; (cp)
(save "NatLeExpSquarePosF")

;; 2023-10-10
;; PosLeExpSquarePosF
(set-goal "all p p**p<=PosF p**2")
(assume "p")
(simp "<-" "PosToNatLe")
(simp "PosToNatExp")
(use "NatLeExpSquarePosF")
;; Proof finished.
;; (cp)
(save "PosLeExpSquarePosF")

;; NatPlusMinusMinusCor
(set-goal "all n,m,l(n<=m -> m<=l -> (l--m)+(m--n)=l--n)")
(assume "n" "m" "l" "n<=m" "m<=l")
(simp "NatPlusComm")
(use "NatPlusMinusMinus")
(use "n<=m")
(use "m<=l")
;; Proof finished.
;; (cp)
(save "NatPlusMinusMinusCor")

;; NatTimesPlusMinus
(set-goal "all n,m (n+m)*(n--m)=n*n--m*m")
(assume "n" "m")
(use "NatLeLtCases" (pt "n") (pt "m"))
;; 3,4
(assume "n<=m")
(assert "n*n<=m*m")
(use-with "NatLeMonTimes" (pt "n") (pt "m") (pt "n") (pt "m") "n<=m"  "n<=m")
;; Assertion proved.
(assume "LeH")
(simp (pf "n*n--m*m=Zero"))
;; 9,10
(simp (pf "n--m=Zero"))
;; 10,11
(use "Truth")
;; 12
(use "NatMinusZero")
(use "n<=m")
;; 10
(use "NatMinusZero")
(use "LeH")
;; ?^4:m<n -> n*n--m*m=(n+m)*(n--m)
(assume "m<n")
(ng #t)
;; ?^16:n*n--n*m+(m*n--m*m)=n*n--m*m
(simp (pf "n*m=m*n"))
(simp "NatPlusMinusMinusCor")
(use "Truth")
;; ?^21:m*n<=n*n
(use "NatLeMonTimes")
(use "NatLtToLe")
(use "m<n")
(use "Truth")
(use "NatLeMonTimes")
(use "Truth")
(use "NatLtToLe")
(use "m<n")
;; 18
(use "NatTimesComm")
;; Proof finished
;; (cp)
(save "NatTimesPlusMinus")

;; End of extensions of nat.scm

;; 2023-10-10.  We now aim at ExpSerEst.  The main part consists of an
;; inequality ExpSerEstAux dealing with pos only.  The goal is to find
;; for given p,q an r such that q*(p**(2*r))<=r**r.  We show that r :=
;; (p*q)**2 is a solution.  Too special to be included in pos.scm.

;; lhs
;;(ppn (pt "q*(p**(2*((p*q)**2)))")) ;ok
;;(pp (pt "q*(p**(2*((p*q)**2)))"))
;; q*p**(2*(p*q)**2)
;;(ppn (pt "q*p**(2*(p*q)**2)"))

;; rhs
;;(ppn (pt "(p*q)**(2*(p*q)**2)"))
;;(pp (pt "(p*q)**(2*(p*q)**2)"))
;; (p*q)**(2*(p*q)**2)
;;(ppn (pt "(p*q)**(2*(p*q)**2)"))

;; (ppn (pt "(p*q)*(p**(2*((p*q)**2)))")) ;ok
;; (pp (pt "(p*q)*(p**(2*((p*q)**2)))"))
;; ;; p*q*p**(2*(p*q)**2)
;; (ppn (pt "p*q*p**(2*(p*q)**2)"))

;; Try SZero
;; ExpSerEstAux
(set-goal "all p,q q*(p**(2*((p*q)**2)))<=(p*q)**(2*(p*q)**2)")
(assume "p" "q")
(use "PosLeTrans" (pt "(q**2)*p**(2*(p*q)**2)"))
;; 3,4
(use "PosLeMonTimes")
(ng #t)
(use "PosLeTrans" (pt "q*1"))
(use "Truth")
(use "PosLeMonTimes")
(use "Truth")
(use "Truth")
(use "Truth")
;; ?^4:q**2*p**(2*(p*q)**2)<=(p*q)**(2*(p*q)**2)
(simp (pf "2*(p*q)**2=(p*q)**2*2"))
;; 12,13
(get 13)
(use "PosTimesComm")
;; ?^12:q**2*p**((p*q)**2*2)<=(p*q)**((p*q)**2*2)
(simp "PosExpTimes")
(simp "PosExpTimes")
(simp "PosExpNatTimes")
;; ?^16:(q*p**((p*q)**2))**2<=(p*q)**((p*q)**2)**2
(use "PosLeMonExpBase")
;; ?^17:q*p**((p*q)**2)<=(p*q)**((p*q)**2)
(simp "<-" (pf "(p**((p*q)**2))*(q**((p*q)**2))=(p*q)**((p*q)**2)"))
;; 18,19
(get 19)
(use "PosExpNatTimes")
;; ?^18:q*p**((p*q)**2)<=p**((p*q)**2)*q**((p*q)**2)
(simp (pf "q*p**((p*q)**2)=(p**((p*q)**2))*q"))
(get 21)
(use "PosTimesComm")
;; ?^20:p**((p*q)**2)*q<=p**((p*q)**2)*q**((p*q)**2)
(use "PosLeMonTimes")
(use "Truth")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "ExpSerEstAux")

;; Aim: modulus for the exponential function (or estimate of the rest)

;; RealExpSerEst
(set-goal "all x,p,q,q0,r(
     Real x -> 
     abs x<<=p -> 
     q=2**(2*(q0+1)) -> 
     r=(p*q)**2 -> abs x**r*(1#PosF(PosToNat r))<<=(1#2**(q0+1)))")
(assume "x" "p" "q" "q0" "r" "Rx" "xBd" "qDef" "rDef")
(use "RealLeTrans" (pt "(RealExp p r)*(1#PosF r)"))
(use "RealLeMonTimes")
(use "RatLeToRealLe")
(use "Truth")
;; ?^6:abs x**r<<=RealExp p(PosToNat r)
(use "RealLeMonExpBase")
(use "RealLeZeroAbs")
(use "Rx")
(use "xBd")
;; ?^4:RealExp p(PosToNat r)*(1#PosF(PosToNat r))<<=(1#2**(q0+1))
(simpreal "<-" "RatExpRealExp")
(simpreal "<-" "RatTimesRealTimes")
(use "RatLeToRealLe")
;; ?^13:RatExp p(PosToNat r)*(1#PosF(PosToNat r))<=(1#2**(q0+1))
(simp "PosToNatToIntId")
(ng #t)
;; ?^15:p**r*2**PosS q0<=PosF(PosToNat r)
(simp "PosTimesComm")
(use "PosLeExpTwosToLe")
;; ?^17:(2**PosS q0*p**r)**2<=PosF(PosToNat r)**2
(use "PosLeTrans" (pt "r**r"))
;; 18,19
(get 19)
(use "PosLeExpSquarePosF")
;; 18
(simp "rDef")
;;   qDef:q=2**(2*(q0+1))
;; -----------------------------------------------------------------------------
;; ?^20:(2**PosS q0*p**((p*q)**2))**2<=(p*q)**2**((p*q)**2)
(simp (pf "PosS q0=q0+1"))
;; ?^21:(2**(q0+1)*p**((p*q)**2))**2<=(p*q)**2**((p*q)**2)
(simp "<-" "PosExpNatTimes")
;; ?^23:2**(q0+1)**2*p**((p*q)**2)**2<=(p*q)**2**((p*q)**2)
(simp "<-" "PosExpTimes")
(simp (pf "(q0+1)*2=2*(q0+1)"))
(simp "<-" "qDef")
;; ?^27:q*p**((p*q)**2)**2<=(p*q)**2**((p*q)**2)
(simp "<-" "PosExpTimes")
(simp (pf "(p*q)**2*2=2*(p*q)**2"))
;; ?^29:q*p**(2*(p*q)**2)<=(p*q)**2**((p*q)**2)
(simp "<-" "PosExpTimes")
(use "ExpSerEstAux")
;; 30
(use "PosTimesComm")
;; 26
(use "PosTimesComm")
;; 22
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealExpSerEst")

;; (pp "RealExpSerEst")
;; all x,p,q,q0,r(
;;  Real x -> 
;;  abs x<<=p -> 
;;  q=2**(2*(q0+1)) -> 
;;  r=(p*q)**2 -> abs x**r*(1#PosF(PosToNat r))<<=(1#2**(q0+1)))

;; Together with (pp "RealExpSerEstRest")
;; all x(
;;  Real x -> 
;;  all m(
;;   abs x<<=(1#2)*Succ m -> 
;;   all l 
;;    RealSum Zero l([n]abs x**(m+n)*(1#PosF(m+n)))<<=abs x**m*(1#PosF m)*2))

;; we have an explicit modulus for the exponential function.

