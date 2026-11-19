;; 2016-11-19.  analysis/realrt.scm
;; New file written by Katharina Wendler

#|
(load "~/git/minlog/init.scm")
(set! COMMENT-FLAG #f)
(libload "nat.scm")
(libload "list.scm")
(libload "pos.scm")
(libload "int.scm")
(libload "rat.scm")
(libload "rea.scm")
(remove-var-name "k" "i" "j" "ml" "ij")
;; natpair.scm uses k,i,j as nat variables and ml, ij as pair variable
(libload "natpair.scm")
(libload "rsum.scm")
(libload "rseq.scm")
(exload "analysis/posrt.scm")
(exload "analysis/ratrt.scm")
(set! COMMENT-FLAG #t)
|#

(display "loading realrt.scm ...") (newline)

;; In posrt.scm and ratrt.scm we have already defined the square root
;; for positive and rational numbers.  Now, we define the square root
;; of a real number using the definitions in ratrt.scm

;; We show that for x=(as,M) for all n the sequence RatRt(as n) 
;; is a Cauchy sequence

;; RealRtSeqRCauchy
(set-goal
 "all as,M(Real(RealConstr as M) -> RCauchy([n]RatRt(as n))([q]M(SZero q)))")
(assume "as" "M" "Rx")
(inst-with-to "RealConstrToCauchy" (pt "as") (pt "M") "Rx" "asCauchy")
(inst-with-to "CauchyElim" (pt "as") (pt "M") "asCauchy" "asCauchyProp")
(intro 0)
(assume "q" "n" "m")
(ng #t)
(assume "nBd" "mBd")
(use "RealLeTrans" (pt "RatRt abs(as n+ ~(as m))"))
(use "RatRtAbsUMinusIneqCor")
(inst-with-to "asCauchyProp" (pt "SZero q") (pt "n") (pt "m") "Hyp")
(use "RealLeTrans" (pt "RatRt(1#2**SZero q)"))
(use "RatRtLe")
(use "Hyp")
(use "nBd")
(use "mBd")
(simp (pf "(1#2**SZero q)=(1#2**q)*(1#2**q)"))
(simpreal "RatRtIdSquared")
(use "RatLeToRealLe")
(use "Truth")
(use "Truth")
(simp "SZeroPosPlus")
(simp "SZeroPosPlus")
(ng #t)
(simp "PosExpTwoPosPlus")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealRtSeqRCauchy")

;; RealRtSeqRealCauchy
(set-goal "all as,M(
 Real(RealConstr as M) -> RealCauchy([n]RatRt(as n))([q]M(SZero q)))")
(assume "as" "M" "Rx")
(inst-with-to "RealConstrToMon" (pt "as") (pt "M") "Rx" "MMon")
(intro 0)
;; ?^5:all n Real(([n0]RatRt(as n0))n)
(assume "n")
(ng #t)
(use "RatRtReal")
;; ?^6:Mon([q]M(SZero q))
(intro 0)
(assume "p1" "q" "p1<=q")
(ng #t)
(inst-with-to "MonElim" (pt "M") "MMon" "MonProp")
(use "MonProp")
(ng #t)
(use "p1<=q")
;; ?^7: RCauchy([n]RatRt(as n))([q]M(SZero q))
(use "RealRtSeqRCauchy")
(auto)
;; Proof finished.
;; (cp)
(save "RealRtSeqRealCauchy")

;; We can now argue that by completeness of the real numbers the limit
;; of RatRt (as n) converges.  Thus, we define the real square root as
;; cRLim of this sequence.

(add-program-constant "RealRtSeq" (py "rea=>nat=>rea"))
(add-computation-rules "RealRtSeq (RealConstr as M) n" "RatRt(as n)")

;; RealRtSeqTotal
(set-totality-goal "RealRtSeq")
(fold-alltotal)
(cases)
(assume "as" "M")
(fold-alltotal)
(assume "n")
(ng #t)
(use "RatRtTotal")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality) 

;; RealRtSeqReal
(set-goal "all x,n Real(RealRtSeq x n)")
(cases)
(assume "as" "M" "n")
(simp "RealRtSeq0CompRule")
(use "RatRtReal")
;; Proof finished.
;; (cp)
(save "RealRtSeqReal")

;; RealRtMod
(add-program-constant "RealRtMod" (py "rea=>pos=>nat"))
(add-computation-rules "RealRtMod (RealConstr as M) p" "M(SZero p)")

;; RealRtModTotal
(set-totality-goal "RealRtMod")
(fold-alltotal)
(cases)
(assume "as" "M")
(fold-alltotal)
(assume "p")
(ng #t)
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

(add-program-constant "RealRt" (py "rea=>rea"))
(add-computation-rules "RealRt x" "cRLim(RealRtSeq x)(RealRtMod x)")

(set-totality-goal "RealRt")
(fold-alltotal)
(cases)
(assume "as" "M")
(ng #t)
(use "cRLimTotal")
(fold-alltotal)
(assume "n")
(ng #t)
(use "RatRtTotal")
(use "TotalVar")
(fold-alltotal)
(assume "q")
(ng #t)
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; RealRtReal
(set-goal "all x(Real x -> Real(RealRt x))")
(cases)
(assume "as" "M" "Rx")
(simp "RealRt0CompRule")
(use "RealLimReal")
(ng #t)
(use "RealRtSeqRealCauchy")
(use "Rx")
;; Proof finished.
;; (cp)
(save "RealRtReal")

;; The above theorems RealRtSeqRCauchy and RealRtSeqRealCauchy show
;; that by completeness of reals the limit exists and thus the above
;; definition is well defined.

;; We can know prove several properties about RealRt, namely for real
;; numbers x and y with 0<<=x,y:
;;
;;        0<+=x -> Sqrt(x)*Sqrt(x)===x    RealRtSquaredId
;;        Sqrt(x)*Sqrt(x)===x             RealRtSquaredIdCor
;;        Sqrt(x)*Sqrt(y)===Sqrt(x*y)     RealRtTimes
;;        Sqrt(x*x)===x                   RealRtIdSquaredCor
;;
;;        x<+=y then Sqrt(x)<<=Sqrt(y)    RealRtLeSLe
;;        x=+=y then Sqrt(x)===Sqrt(y)    RealRtEqSToEqCompat

;;        x<<=y then Sqrt(x)<<=Sqrt (y)   RealRtLe
;;        x===y then Sqrt(x)===Sqrt(y)    RealRtCompat
;;        0<+= RealRt x                   RealRtZeroLeS
;;        Sqrt(x+y)<<=Sqrt(x)+Sqrt(y)     RealRtPlusIneq
;;        RealRt 0 =+= 0                  RealRtZeroEqS
;;        RealRt 0===0                    RealRtZeroEq
;;        x<<=0 then RealRt x===0         RealRtNPosZeroId

;;        RealRt a===RatRt a              RatRtToRealRt
;;        RealRt 1===1                    RealRtOneId
;;        RealRt (x**n)===(RealRt x)**n   RealRtExp

;; RealRtConvLim
(set-goal "all x(Real x -> RealConvLim(RealRtSeq x)(RealRt x)(RealRtMod x))")
(cases)
(assume "as" "M" "Rx")
(ng #t)
(use "RealCompleteCor")
(use "RealRtSeqRealCauchy")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealRtConvLim")

;; RealRtSquaredIdAux
(set-goal "all x(
     Real x -> 
     RealConvLim([n]RealRtSeq x n*RealRtSeq x n)(RealRt x*RealRt x)
     ([p]x mod(SZero(NatToPos(cRBound x)+PosS p))))")
(cases)
(assume "as" "M" "Rx")
(ng #t)
(inst-with-to "RealConvLimTimesSym"
 (pt "RealRtSeq (RealConstr as M)") (pt "RealRt (RealConstr as M)")
 (pt "[p]M(SZero p)") (pt "RealRtSeq(RealConstr as M)")
 (pt "RealRt (RealConstr as M)") (pt "[p]M(SZero p)") "Hyp")
(defnc "p" "NatToPos(cRBound(RealConstr as M))")
(inst-with-to "Hyp" (pt "p") (pt "p") "Prop")
(drop "Hyp")
(ng "Prop")
(inst-with-to "Prop" (pt "[r]M(SZero(PosS(p+r)))") "Prop2")
(drop "Prop")

(inst-with-to "RealRtConvLim" (pt "RealConstr as M") "Rx" "ConvLimProp")
(ng "ConvLimProp")

(assert "all n abs(RatRt(as n))<<=2**p")
(simp "pDef")
(assume "n")
(simpreal "RealEqAbsId")
(assert "all n as n<=2**(cRBound(RealConstr as M)+cRBound(RealConstr as M))")
(assume "m")
(use "RatLeTrans" (pt "2**(cRBound(RealConstr as M))"))
(inst-with-to "RealBoundProp" (pt "RealConstr as M") "Rx" "BdProp")
(ng "BdProp")
(use "RatLeTrans" (pt "abs(as m)"))
(use "Truth")
(use "BdProp")
(ng #t)
(use "NatLeMonTwoExp")
(use "Truth")
(assume "asBd")

(assert "2**NatToPos(cRBound(RealConstr as M))===
 RatRt(2**(NatToPos(cRBound(RealConstr as M)))*
       2**(NatToPos(cRBound(RealConstr as M))))")
(simpreal "<-" "PosRtToRatRtEq")
(simpreal "PosRtIdSquared")
(use "RatEqvToRealEq")
(ng #t)
(use "Truth")
(assume "Eq")

(inst-with-to "RatRtReal" (pt "as n") "RRtas")
(simpreal "Eq")
(use "RatRtLe")
(simp (pf "2**NatToPos(cRBound(RealConstr as M))=2**cRBound(RealConstr as M)"))
(simp "PosExpTwoNatPlus")
(use "asBd")
;; ?^52:2**NatToPos(cRBound(RealConstr as M))=2**cRBound(RealConstr as M)
(defnc "m" "cRBound(RealConstr as M)")
(simp "<-" "mDef")
(ng #t)
(simp "PosToNatToPosId")
(use "Truth")
(simp "mDef")
(simp "RBoundExFree")
(ng #t)
(use "Truth")
(use "Rx")
(use "RealLeSToLe")
(realproof)
(use-with "RatRtReal" (pt "as n"))
(use "RatRtZeroLeS")
(assume "RtasBd")

(inst-with-to "Prop2" "ConvLimProp" "ConvLimProp" "RtasBd" "RtasBd" "Prop3")
(drop "Prop2" "ConvLimProp" "RtasBd")
(simp "<-" "pDef")
(use "Prop3")
(assume "r")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealRtSquaredIdAux")

;; RealRtSquaredId
(set-goal "all x(Real x -> 0<+=x -> RealRt x*RealRt x===x)")
(cases)
(assume "as" "M" "Rx" "ZeroLeS")
(inst-with-to "RealLeSElim" (pt "0") (pt "RealConstr as M") "ZeroLeS" "LeSProp")
(ng "LeSProp")
(use "RealConvLimUniq" (pt "[n] RealRtSeq (RealConstr as M) n*RealRtSeq(RealConstr as M) n") (pt "([p] M(SZero(NatToPos(cRBound (RealConstr as M))+PosS p)))") (pt "M"))
(inst-with-to "RealRtSquaredIdAux" (pt "RealConstr as M") "Rx" "Hyp")
(ng)
(use "Hyp")
;; ?^8:RealConvLim([n]RealRtSeq(RealConstr as M)n*RealRtSeq(RealConstr as M)n)
;;    (RealConstr as M)  M
(intro 0)
(assume "n")
(ng #t)
(inst-with-to "RatRtReal" (pt "as n") "RRtas")
(autoreal)
(use-with "RealConstrToMon" (pt "as") (pt "M") "Rx")
(intro 0)
(assume "p" "n" "Mp<=n")
(ng #t)
;; ?^22:abs(RatRt(as n)*RatRt(as n)+RealConstr([n0]~(as n0))M)<<=(1#2**p)
(cases (pt "as n"))
(cases)
;; 24-26
;; as n pos
(assume "p1" "q1" "asnEq")
(simp "<-" "RealUMinus0CompRule")
(simpreal "RatRtSquaredId")
(simp "<-" "asnEq")
(use "RealConstrToConvLimProp")
(use "Rx")
(use "Mp<=n")
(use "Truth")
;; 25
;; as n =0
(assume "q1" "asnEq")
(simp "<-" "RealUMinus0CompRule")
(simpreal "RatRtSquaredId")
(simp "<-" "asnEq")
(use "RealConstrToConvLimProp")
(use "Rx")
(use "Mp<=n")
(use "Truth")
;; 26
;; neg case
(assume "p1" "q1" "EqH")
(simp "<-" "RealUMinus0CompRule")
(simp "RatRt2CompRule")
(use "RealLeTrans" (pt "abs((IntN p1#q1)+ ~(RealConstr as M))"))
(use "RealLeSToLe")
(autoreal)
(intro 0)
(assume "m")
(ng #t)
(simp "RatAbsPlusUMinus")
(simprat (pf "~(IntN p1#q1)==(p1#q1)"))
(cases (pt "0<=as m"))
;; 55,56
(assume "asNNeg")
(simp "RatAbsId")
(simp "RatAbsId")
(ng #t)
(use "Truth")
(simp (pf "0=RatPlus 0 0"))
(use "RatLeMonPlus")
(use "asNNeg")
(use "Truth")
(use "Truth")
(use "asNNeg")
;; 56
(assume "LeF")
(use "EfAtom")
(use "LeF")
(use "LeSProp")
(use "Truth")
;; 45
(simp "<-" 5)
(use "RealConstrToConvLimProp")
(use "Rx")
(use "Mp<=n")
;; Proof finished.
;; (cp)
(save "RealRtSquaredId")

;; Can we show this with only the condition 0<<=x? Yes:

;; RealRtSquaredIdCor
(set-goal "all x(Real x -> 0<<=x -> RealRt x*RealRt x===x)")
(cases)
(assume "as" "M" "Rx" "ZeroLe")
(use "RealConvLimUniq"
 (pt "[n]RealRtSeq (RealConstr as M) n*RealRtSeq(RealConstr as M)n")
 (pt "[p]M(SZero(NatToPos(cRBound (RealConstr as M))+PosS p))")
 (pt "[p]M(PosS(PosS(PosS p)))"))
(inst-with-to "RealRtSquaredIdAux" (pt "RealConstr as M") "Rx" "Hyp")
(ng)
(use "Hyp")
(inst-with-to "RealConstrToMon" (pt "as") (pt "M") "Rx" "MMon")
(inst-with-to "MonElim" (pt "M") "MMon" "MMonProp")
;; ?^12:RealConvLim([n]RealRtSeq(RealConstr as M)n*RealRtSeq(RealConstr as M)n)
;;     (RealConstr as M)([p]M(PosS(PosS(PosS p))))
(intro 0)
(assume "n")
(ng #t)
(inst-with-to "RatRtReal" (pt "as n") "RRtas")
(autoreal)
;; 15 Mon 
(intro 0)
(assume "p" "q" "p<=q")
(ng #t)
(use "MMonProp")
(ng #t)
(use "p<=q")
;; 16 RConvLim
(intro 0)
(assume "p" "n" "Mp+3<=n")
(ng)
;; ?^28:abs(RatRt(as n)*RatRt(as n)+RealConstr([n0]~(as n0))M)<<=(1#2**p)
(cases (pt "as n"))
(cases)
;; 30-32
;; as n pos
(assume "p1" "q1" "asnEq")
(simp "<-" "RealUMinus0CompRule")
(simpreal "RatRtSquaredId")
(simp "<-" "asnEq")
(use "RealConstrToConvLimProp")
(use "Rx")
(use "NatLeTrans" (pt "M(PosS(PosS(PosS p)))"))
(use "MMonProp")
(use "PosLeTrans" (pt "PosS(PosS p)"))
(use "PosLeTrans" (pt "PosS p"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "Mp+3<=n")
(use "Truth")
;; 31
;; as n =0
(assume "q1" "asnEq")
(simp "<-" "RealUMinus0CompRule")
(simpreal "RatRtSquaredId")
(simp "<-" "asnEq")
(use "RealConstrToConvLimProp")
(use "Rx")
(use "NatLeTrans" (pt "M(PosS(PosS(PosS p)))"))
(use "MMonProp")
(use "PosLeTrans" (pt "PosS(PosS p)"))
(use "PosLeTrans" (pt "PosS p"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "Mp+3<=n")
(use "Truth")
;; 32
;; neg case
(assume "p1" "q1" "EqH")
(simp "RatRt2CompRule")

(assert "RealTimes 0 0+RealConstr([n]~(as n))M===
 ~(as n)+((as n)+RealConstr([n]~(as n))M)")
(simp "<-" "RealUMinus0CompRule")
(simpreal "RealTimesZero")
(simpreal "RealZeroPlus")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusComm")
(simpreal "RealPlusAssoc")
(use "RealEqSym")
(inst-with-to "RealUMinusReal"(pt "RealConstr as M") "Rx" "MinusRx")
(assert "Real (as n)")
(realproof)
(assume "Ras")
(inst-with-to "RealEqvPlusMinus"
 (pt "~(RealConstr as M)") (pt "as n") "MinusRx" "Ras" "Hyp")
(use "Hyp")
(autoreal)
(assume "Eq")
(simpreal "Eq")

;; ?^90:abs(~(as n)+(as n+RealConstr([n0]~(as n0))M))<<=(1#2**p)
(use "RealLeTrans" (pt "(1#2**PosS p)+(1#2**PosS p)"))
(simp "<-" "RealUMinus0CompRule")
(simpreal "RatUMinusRealUMinus")
(defnc "x" "RealUMinus (as n)")
(defnc "y" "as n+ ~(RealConstr as M)")
(simp "<-" "xDef")
(simp "<-" "yDef")

(assert "Real x")
(simp "xDef")
(realproof)
(assume "R1")

(assert "Real y")
(simp "yDef")
(realproof)
(assume "R2")

(use "RealLeTrans" (pt "abs x+abs y"))
(use "RealLeAbsPlus")
(autoreal)
;; ?^120:abs x+abs y<<=(1#2**PosS p)+(1#2**PosS p)
(simpreal "RatPlusRealPlus")
(use "RealLeMonPlusTwo")
(simp "xDef")
(drop "MMon" "Eq")
(inst-with-to "RealZeroLeRtSquaredIdAux"
 (pt "as") (pt "M") "ZeroLe" (pt "PosS p") (pt "n") "Mp+3<=n" "AuxProp")
(ng #t)
(use "RatLeToRealLe")
(use "AuxProp")
(simp "EqH")
(use "Truth")
;; ?^125:abs y<<=(1#2**PosS p)
(simp "yDef")
(use "RealConstrToConvLimProp")
(use "Rx")
(use "NatLeTrans" (pt "M(PosS(PosS(PosS p)))"))
(use "MMonProp")
(use "PosLeTrans" (pt "PosS(PosS p)"))
(use "PosLeTrans" (pt "PosS p"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "Mp+3<=n")
(use "RatLeToRealLe")
(simprat "RatPlusHalfExpPosS")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealRtSquaredIdCor")

;; RealRtTimesAux1
(set-goal "all x,y(
     Real x -> 
     Real y -> 
     RealConvLim([n]RealRtSeq x n*RealRtSeq y n)(RealRt x*RealRt y)
     ([p]
       y mod(SZero(NatToPos(cRBound x)+PosS p))max 
       x mod(SZero(NatToPos(cRBound y)+PosS p))))")
(cases)
(assume "as" "M")
(cases)
(assume "bs" "N" "Rx" "Ry")
(ng #t)
(inst-with-to "RealConvLimTimesSym" (pt "RealRtSeq(RealConstr as M)")
 (pt "RealRt(RealConstr as M)") (pt "[p]M(SZero p)")
 (pt "RealRtSeq(RealConstr bs N)")
 (pt "RealRt(RealConstr bs N)") (pt "[p]N(SZero p)") "Hyp")
(ng "Hyp")
;; Auxiliary hypothesis
(assert "all as,n,p(as n<=2**p -> abs(RatRt(as n))<<=2**p)")
(assume "as0" "n" "p" "Ineq")
(simpreal "RealEqAbsId")
(use "RealLeTrans" (pt "RatRt(2**p*2**p)"))
(use "RatRtLe")
(use "RatLeTrans" (pt "2**p"))
(use "Ineq")
(ng #t)
(simp "PosExpTwoPosPlus")
(simp "TwoExpPosLe")
(use "Truth")
(simpreal "<-" "PosRtToRatRtEq")
(simpreal "PosRtIdSquared")
(use "RatLeToRealLe")
(use "Truth")
(use "RealLeSToLe")
(realproof)
(use "RatRtReal")
(use "RatRtZeroLeS")
;; Assertion proved
(assume "AuxHyp")

(defnc "p" "NatToPos(cRBound(RealConstr as M))")
(defnc "q" "NatToPos(cRBound(RealConstr bs N))")
(inst-with-to "Hyp" (pt "p") (pt "q") "Hyp1")
(drop "Hyp")
(use "Hyp1")
;; ?^47:RealConvLim([n]RatRt(as n))(cRLim([n]RatRt(as n))([p]M(SZero p)))
;;     ([p]M(SZero p))
(inst-with-to "RealRtConvLim" (pt "RealConstr as M") "Rx" "xConvLimProp")
(use "xConvLimProp")
;; ?^48:RealConvLim([n]RatRt(bs n))(cRLim([n]RatRt(bs n))([p]N(SZero p)))
;;     ([p]N(SZero p))
(inst-with-to "RealRtConvLim" (pt "RealConstr bs N") "Ry" "yConvLimProp")
(use "yConvLimProp")
;; ?^49:all n abs(RatRt(as n))<<=2**p
(assume "n")
(use "AuxHyp")
(simp "pDef")
(inst-with-to "RealBoundProp" (pt "RealConstr as M") "Rx" (pt "n") "asBd")
(ng)
(use "RatLeTrans" (pt "abs(as n)"))
(use "Truth")
(simp "PosToNatToPosId")
(use "asBd")
(simp "RBoundExFree")
(ng #t)
(use "Truth")
(autoreal)
;; ?^50:all n abs(RatRt(bs n))<<=2**q
(assume "n")
(use "AuxHyp") 
(simp "qDef")
(inst-with-to "RealBoundProp" (pt "RealConstr bs N") "Ry" (pt "n") "bsBd")
(ng)
(use "RatLeTrans" (pt "abs(bs n)"))
(use "Truth")
(simp "PosToNatToPosId")
(use "bsBd")
(simp "RBoundExFree")
(ng #t)
(use "Truth")
(autoreal)
;; ?^51
(assume "r")
(ng #t)
(simp "pDef")
(simp "qDef")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealRtTimesAux1")

;; 2026-11-15.  Done up to this point.

;; RealRtTimesAux2
(set-goal "all x,y(
     Real x -> 
     Real y -> 
     0<<=x -> 
     0<<=y -> 
     RealConvLim([n]RealRtSeq x n*RealRtSeq y n)(RealRt(x*y))
     ([p]
       x mod(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBound y)))max 
       y mod(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBound x)))))")
(cases)
(assume "as" "M")
(cases)
(assume "bs" "N" "Rx" "Ry" "0<=x" "0<=y")

(inst-with-to "RealRtSeqRealCauchy"
 (pt "[n] as n*bs n")
 (pt "[p0]M(PosS(p0+NatToPos(cRBd bs N)))max N(PosS(p0+NatToPos(cRBd as M)))")
 "RealCauchyHyp")

(assert "Real(RealConstr([n]as n*bs n)
                 ([p]
                   M(PosS(p+NatToPos(cRBd bs N)))max 
                   N(PosS(p+NatToPos(cRBd as M)))))")
(simp "<-" "RealTimes0CompRule")
(realproof)
(assume "RTimesNg")

(assert "RealCauchy([n]RatRt(as n*bs n))
        ([p]
          M(PosS(SZero p+NatToPos(cRBd bs N)))max 
          N(PosS(SZero p+NatToPos(cRBd as M))))")
(use "RealCauchyHyp")
(use "RTimesNg")
(assume "RCProp")

(assert "Real(RealRt(RealConstr as M*RealConstr bs N))")
(use "RealLimReal")
;; ?^18:RealCauchy([n]RatRt(as n*bs n))
;;     ([p]
;;       M(PosS(SZero p+NatToPos(cRBd bs N)))max 
;;       N(PosS(SZero p+NatToPos(cRBd as M))))
(use "RCProp")
(assume "RRealRtTimes")

(drop "RealCauchyHyp" "RTimesNg")
(intro 0)
(assume "n")
(ng #t)
(inst-with-to "RatRtReal" (pt "as n") "RRtas")
(inst-with-to "RatRtReal" (pt "bs n") "RRtbs")
(realproof)
(use "RRealRtTimes")
;; 23 Mon
(inst-with-to "RealTimesReal"
 (pt "RealConstr as M") (pt "RealConstr bs N") "Rx" "Ry" "Rxy")
(ng)
(inst-with-to "RealToMon" (pt "(RealConstr([n]as n*bs n)
  ([p]M(PosS(p+NatToPos(cRBd bs N)))max N(PosS(p+NatToPos(cRBd as M)))))")
 "Rxy" "MonTimes")
(simp "<-" "EqRBdRBound")
(simp "<-" "EqRBdRBound")
(ng #t)
(intro 0)
(assume "p" "q" "p<=q")
(ng)
(inst-with-to "MonElim" (pt "[p]
             M(PosS(p+NatToPos(cRBd bs N)))max 
             N(PosS(p+NatToPos(cRBd as M)))")
 "MonTimes" (pt "SZero (PosS(PosS(PosS p)))")
 (pt "SZero (PosS(PosS(PosS q)))") "MonHyp")
(ng "MonHyp")
(use "MonHyp")
(use "p<=q")
;; 24 RConvLim
(intro 0)
(assume "p" "n" "Kp<=n")
(ng)
(cases (pt "0<=as n"))
;; 49,50
(assume "asNNeg")
(cases (pt "0<=bs n"))
;; 52,53
(assume "bsNNeg")
(simpreal "RatRtTimes")
(inst-with-to "RatRtReal" (pt "as n*bs n") "RRtasbs")
(inst-with-to "RealComplete" (pt "[n0]RatRt(as n0*bs n0)") (pt "[p0]
             M(PosS(SZero p0+NatToPos(cRBd bs N)))max 
             N(PosS(SZero p0+NatToPos(cRBd as M)))") "ComplHyp")

(assert "RealCauchy([n]RatRt(as n*bs n))
           ([p]
             M(PosS(SZero p+NatToPos(cRBd bs N)))max 
             N(PosS(SZero p+NatToPos(cRBd as M))))")
(inst-with-to "RealRtSeqRealCauchy" (pt "[n0] as n0*bs n0")
	      (pt "[p]
       M(PosS(p+NatToPos(cRBd bs N)))max 
       N(PosS(p+NatToPos(cRBd as M)))") "Hyp1")

(assert "Real
       (RealConstr([n]as n*bs n)
        ([p]M(PosS(p+NatToPos(cRBd bs N)))max N(PosS(p+NatToPos(cRBd as M)))))")
(simp "<-" "RealTimes0CompRule")
(realproof)
(assume "RTimes")
(inst-with-to "Hyp1" "RTimes" "Hyp2")
(drop "Hyp1" "RRtasbs")
(ng "Hyp2")
(use "Hyp2")
(assume "RCauchy1")

(inst-with-to "ComplHyp" "RCauchy1" "ComplProp")
(drop "ComplHyp" "RCauchy1")
(use "ComplProp")
(ng #t)
(simphyp-to "Kp<=n" "<-" "EqRBdRBound" "Kp<=n2")
(simphyp-to "Kp<=n2" "<-" "EqRBdRBound" "Kp<=n3")
(drop "Kp<=n" "Kp<=n2")
(ng "Kp<=n3")
(use "NatLeTrans"
 (pt "M(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBd bs N)))max                       N(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBd as M)))"))
(inst-with-to "RealTimesReal" (pt "RealConstr as M") (pt "RealConstr bs N")
 "Rx" "Ry" "Rxy")
(ng)
(inst-with-to "RealToMon"
 (pt "(RealConstr([n]as n*bs n)
      ([p]M(PosS(p+NatToPos(cRBd bs N)))max N(PosS(p+NatToPos(cRBd as M)))))")
 "Rxy" "MonTimes")
(ng "MonTimes")
(inst-with-to "MonElim" (pt "[p]
             M(PosS(p+NatToPos(cRBd bs N)))max 
             N(PosS(p+NatToPos(cRBd as M)))")
 "MonTimes" (pt "SZero p") (pt "SZero (PosS(PosS(PosS p)))") "MonHyp")
(ng "MonHyp")
(use "MonHyp")
(use "PosLeTrans" (pt "PosS(PosS p)"))
(use "PosLeTrans" (pt "PosS p"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "Kp<=n3")
(use "bsNNeg")
(use "asNNeg")
;; 53
;; case bs n<0
(assume "0!<=bs")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "bs n") "0!<=bs" "bsNeg")
(drop "0!<=bs")
(inst-with-to "RatLtToLe" (pt "bs n") (pt "0#1") "bsNeg" "bsNPos")
(drop "bsNeg")
(inst-with-to "RatRtNPosZeroId" (pt "bs n") "bsNPos" "RtbsZero")
(inst-with-to "RatRtReal" (pt "bs n") "RRtbs")
(inst-with-to "RatRtReal" (pt "as n") "RRtas")
(simpreal "RtbsZero")
(simpreal "RealTimesZero")
(simpreal "RealZeroPlus")
;; 118

(assert " ~(cRLim([n0]RatRt(as n0*bs n0))
            ([p0]
             M(PosS(SZero p0+NatToPos(cRBd bs N)))max 
             N(PosS(SZero p0+NatToPos(cRBd as M)))))===
         (RatRt(as n*bs n)+ ~(cRLim([n0]RatRt(as n0*bs n0))
                                    ([p0]
                                      M(PosS(SZero p0+NatToPos(cRBd bs N)))max 
                                      N(PosS(SZero p0+NatToPos(cRBd as M))))))")

(inst-with-to "RatLeTimesZero" (pt "as n") (pt "bs n") "asNNeg" "bsNPos"
 "asbsNPos")
(inst-with-to "RatRtNPosZeroId" (pt "as n*bs n") "asbsNPos" "ZeroEq")
(simpreal "ZeroEq")
(ng #t)
(simpreal "RealZeroPlus")
(use "RealEqRefl")
(autoreal)
(assume "Eq")
(simpreal "Eq")
(drop "Eq" "0!<=bs" "RtbsZero")
;; 133
(inst-with-to "RealComplete" (pt "[n] RatRt(as n* bs n)")
	      (pt "[p0]
              M(PosS(SZero p0+NatToPos(cRBd bs N)))max 
              N(PosS(SZero p0+NatToPos(cRBd as M)))")
	      "RCProp"
	      "CompleteHyp")
(ng "CompleteHyp")
(use "CompleteHyp")
(simphyp-to "Kp<=n" "<-" "EqRBdRBound" "Kp<=n2")
(simphyp-to "Kp<=n2" "<-" "EqRBdRBound" "Kp<=n3")
(drop "Kp<=n" "Kp<=n2")
(ng "Kp<=n3")

(use "NatLeTrans"
 (pt "M(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBd bs N)))max                       N(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBd as M)))"))
(inst-with-to "RealTimesReal"
 (pt "RealConstr as M") (pt "RealConstr bs N") "Rx" "Ry" "Rxy")
(ng)
(inst-with-to "RealToMon"
 (pt "(RealConstr([n]as n*bs n)
      ([p]M(PosS(p+NatToPos(cRBd bs N)))max N(PosS(p+NatToPos(cRBd as M)))))")
 "Rxy" "MonTimes")
(ng "MonTimes")
(inst-with-to "MonElim"
 (pt "[p]M(PosS(p+NatToPos(cRBd bs N)))max 
         N(PosS(p+NatToPos(cRBd as M)))") "MonTimes"
 (pt "SZero p") (pt "SZero (PosS(PosS(PosS p)))") "MonHyp")
(ng "MonHyp")
(use "MonHyp")
(use "PosLeTrans" (pt "PosS(PosS p)"))
(use "PosLeTrans" (pt "PosS p"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "Kp<=n3")
(autoreal)
;; 50
;; as neg
(assume "0!<=as")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "as n") "0!<=as" "asNeg")
(drop "0!<=as")

(assert
 "RatRt(as n)*RatRt(bs n) +
    ~(cRLim
       ([n0]RatRt(as n0*bs n0))
       ([p0]
          M(PosS(SZero p0+NatToPos(cRBd bs N)))max
          N(PosS(SZero p0+NatToPos(cRBd as M)))))
  ===
  ~(RatRt(as n*bs n)) +
    (RatRt(as n*bs n) +
       ~(cRLim
          ([n0]RatRt(as n0*bs n0))
          ([p0]
             M(PosS(SZero p0+NatToPos(cRBd bs N)))max
             N(PosS(SZero p0+NatToPos(cRBd as M))))))")
(inst-with-to "RatRtNegZeroId" (pt "as n") "asNeg" "RtasZero")
(inst-with-to "RatRtReal" (pt "bs n") "RRtbs")
(inst-with-to "RatRtReal" (pt "as n") "RRtas")
(inst-with-to "RatRtReal" (pt "as n*bs n") "RRtasbs")
(simpreal "RtasZero")
(simpreal "RealZeroTimes")
(simpreal "RealZeroPlus")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusComm")
(simpreal "RealPlusAssoc")
(simpreal "RealEqvPlusMinus")
(use "RealEqRefl")
(autoreal)
(assume "Eq")
(simpreal "Eq")
(drop "Eq")
(defnc "x1" "~(RatRt(as n*bs n))")
(defnc "y1" "RatRt(as n*bs n)+ 
           ~(cRLim([n0]RatRt(as n0*bs n0))
             ([p0]
               M(PosS(SZero p0+NatToPos(cRBd bs N)))max 
               N(PosS(SZero p0+NatToPos(cRBd as M)))))")
(inst-with-to "RatRtReal" (pt "as n*bs n") "RRtasbs")
(assert "Real x1")
(simp "x1Def")
(autoreal)
(assume "Rx1")
(assert "Real y1")
(simp "y1Def")
(autoreal)
(assume "Ry1")
(simp "<-" "x1Def")
(simp "<-" "y1Def")
(use "RealLeTrans" (pt "abs x1+abs y1"))
(use "RealLeAbsPlus")
(autoreal)
;; ?^224:abs x1+abs y1<<=(1#2**p)
(use "RealLeTrans" (pt "RealPlus (1#2**PosS p) (1#2**PosS p)"))
(use "RealLeMonPlusTwo")
(cases (pt "0<=bs n"))
(assume "bsNNeg")
(simp "x1Def")

(assert "as n<=0")
(use "RatLtToLe")
(use "asNeg")
(assume "asNPos")

(inst-with-to "RatLeTimesZero"
 (pt "bs n") (pt "as n") "bsNNeg" "asNPos" "bsasNPos")
(simp "RatTimesComm")
(inst-with-to "RatRtNPosZeroId" (pt "bs n*as n") "bsasNPos" "ZeroEq")
(simpreal "ZeroEq")
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
;; 232
;; bs n<0
(assume "0!<=bs")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "bs n") "0!<=bs" "bsNeg")
(simp "x1Def")

(assert "as n*bs n<=(1#2**PosS p)*(1#2**PosS p)")
(simp "<-" "RatAbsId")
(simp "RatAbsTimes")
(use "RatLeMonTimesTwo")
(use "Truth")
(use "Truth")
(inst-with-to "RealZeroLeRtSquaredIdAux" (pt "as") (pt "M") "0<=x" "Hyp")
(use "Hyp")
(use "NatLeTrans" (pt "M(PosS (SZero(PosS(PosS(PosS p)))+
                               NatToPos(cRBound(RealConstr bs N))))"))
(inst-with-to "RealConstrToMon" (pt "as") (pt "M") "Rx" "MMon")
(inst-with-to "MonElim" (pt "M") "MMon" "MProp")
(use "MProp")
(ng #t)
(use "PosLeTrans" (pt "SZero(PosS(PosS(PosS p)))"))
(use "PosLeTrans" (pt "PosS(PosS(PosS p))"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "NatLeTrans" (pt "M(PosS
              (SZero(PosS(PosS(PosS p)))+NatToPos(cRBound(RealConstr bs N))))
           max 
             N(PosS
              (SZero(PosS(PosS(PosS p)))+NatToPos(cRBound(RealConstr as M))))"))
(use "NatMaxUB1")
(use "Kp<=n")
(use "asNeg")
;; ?^259:abs(bs n)<=(1#2**PosS p)
(inst-with-to "RealZeroLeRtSquaredIdAux" (pt "bs") (pt "N") "0<=y" "Hyp")
(use "Hyp")
(use "NatLeTrans" (pt "N(PosS (SZero(PosS(PosS(PosS p)))+
                               NatToPos(cRBound(RealConstr as M))))"))
(inst-with-to "RealConstrToMon" (pt "bs") (pt "N") "Ry" "NMon")
(inst-with-to "MonElim" (pt "N") "NMon" "NProp")
(use "NProp")
(ng #t)
(use "PosLeTrans" (pt "SZero(PosS(PosS(PosS p)))"))
(use "PosLeTrans" (pt "PosS(PosS(PosS p))"))
(use "Truth")
(use "Truth")
(use "Truth")
(use "NatLeTrans" (pt "M(PosS
              (SZero(PosS(PosS(PosS p)))+NatToPos(cRBound(RealConstr bs N))))
           max 
             N(PosS
              (SZero(PosS(PosS(PosS p)))+NatToPos(cRBound(RealConstr as M))))"))
(use "NatMaxUB2")
(use "Kp<=n")
(use "bsNeg")
;; ?^254:0<=as n*bs n
(use "RatLtToLe")
(use "RatNegLtZeroTimes")
(use "asNeg")
(use "bsNeg")
(assume "Ineq")
(simpreal "RealAbsUMinus")
(simpreal "RealEqAbsId")
(use "RealLeTrans" (pt "RatRt((1#2**PosS p)*(1#2**PosS p))"))
(use "RatRtLe")
(use "Ineq")
(simpreal "RatRtIdSquared")
(use "RatLeToRealLe")
(use "Truth")
(use "Truth")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(autoreal)
;; ?^230:abs y1<<=(1#2**PosS p)
(simp "y1Def")
(inst-with-to "RealComplete" (pt "[n0]RatRt(as n0*bs n0)")
	      (pt "[p0]
              M(PosS(SZero p0+NatToPos(cRBd bs N)))max 
              N(PosS(SZero p0+NatToPos(cRBd as M)))")
	      "RCProp" "CompleteHyp")
(ng)
(use "CompleteHyp")
(use "NatLeTrans"
 (pt "M(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBd bs N)))max                       N(PosS(SZero(PosS(PosS(PosS p)))+NatToPos(cRBd as M)))"))
(inst-with-to "RealTimesReal"
 (pt "RealConstr as M") (pt "RealConstr bs N") "Rx" "Ry" "Rxy")
(ng)
(inst-with-to "RealToMon"
 (pt "(RealConstr([n]as n*bs n)
       ([p]M(PosS(p+NatToPos(cRBd bs N)))max N(PosS(p+NatToPos(cRBd as M)))))")
 "Rxy" "MonTimes")
(ng "MonTimes")
(inst-with-to "MonElim"
 (pt "[p]M(PosS(p+NatToPos(cRBd bs N)))max 
         N(PosS(p+NatToPos(cRBd as M)))") "MonTimes" (pt "SZero (PosS p)")
 (pt "SZero (PosS(PosS(PosS p)))") "MonHyp")
(ng "MonHyp")
(use "MonHyp")
(use "PosLeTrans" (pt "PosS p"))
(use "Truth")
(use "Truth")
(simphyp-to "Kp<=n" "<-" "EqRBdRBound" "Kp<=n2")
(simphyp-to "Kp<=n2" "<-" "EqRBdRBound" "Kp<=n3")
(drop "Kp<=n" "Kp<=n2" "CompleteHyp")
(ng "Kp<=n3")
(use "Kp<=n3")
;; ?^228:RealPlus(1#2**PosS p)(1#2**PosS p)<<=(1#2**p)
(simpreal "<-" "RatPlusRealPlus")
(use "RatLeToRealLe")
(simprat "RatPlusHalfExpPosS")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealRtTimesAux2")

;; 2026-11-16.  Done up to this point.
;; With these two auxiliary lemmas we can now use the uniqueness of a limit to
;; show that:

;; RealRtTimes
(set-goal "all x,y(0<<=x -> 0<<=y -> RealRt x*RealRt y===RealRt(x*y))")
(assume "x" "y" "0<=x" "0<=y")
(use "RealConvLimUniq"
 (pt "[n] RealRtSeq x n*RealRtSeq y n")
 (pt "[p](y mod(SZero(NatToPos(cRBound x)+PosS p)))max
         (x mod(SZero(NatToPos(cRBound y)+PosS p)))")
 (pt "[p]x mod(PosS(SZero (PosS(PosS(PosS p)))+NatToPos(cRBound y)))max
         y mod(PosS(SZero (PosS(PosS(PosS p)))+NatToPos(cRBound x)))"))
(use "RealRtTimesAux1")
(autoreal)
(use "RealRtTimesAux2")
(autoreal)
(use "0<=x")
(use "0<=y")
;; Proof finished.
;; (cp)
(save "RealRtTimes")

;; RealRtIdSquaredCor
(set-goal "all x(0<<=x -> RealRt(x*x)===x)")
(assume "x" "0<=x")
(simpreal "<-" "RealRtTimes")
(use "RealRtSquaredIdCor")
(autoreal)
(use "0<=x")
(use "0<=x")
(use "0<=x")
;; Proof finished
;; (cp)
(save "RealRtIdSquaredCor")

;; RealRtLeSLe
(set-goal "all x,y(Real x -> Real y -> x<+=y -> RealRt x<<=RealRt y)")
(cases)
(assume "as" "M")
(cases)
(assume "bs" "N" "Rx" "Ry" "x<=y")
(ng #t)
(use "RealConvLimLe"
 (pt "[n]RatRt(as n)") (pt "[n]RatRt(bs n)")
 (pt "[p]M(SZero p)") (pt "[p]N(SZero p)"))
;; ?^7:all n ([n0]RatRt(as n0))n<<=([n0]RatRt(bs n0))n
(assume "n")
(ng #t)
(inst-with-to "RealConstrLeSElim" (pt "as") (pt "M") (pt "bs") (pt "N")
 "x<=y" "LeSProp")
(use "RatRtLe")
(use "LeSProp")
(inst-with-to "RealRtConvLim" (pt "RealConstr as M") "Rx" "xHyp")
(ng "xHyp")
(use "xHyp")
(inst-with-to "RealRtConvLim" (pt "RealConstr bs N") "Ry" "yHyp")
(ng "yHyp")
(use "yHyp")
;; Proof finished.
;; (cp)
(save "RealRtLeSLe")

;; ReatRtEqSToEqCompat
(set-goal "all x,y(Real x -> Real y -> x=+=y -> RealRt x===RealRt y)")
(assume "x" "y" "Rx" "Ry" "EqS")
(intro 0)
(assert "x<+=y")
(intro 0)
(assume "n")
(inst-with-to "RealEqSElim" (pt "x") (pt "y") "EqS" "EqSProp")
(simprat "EqSProp")
(use "Truth")
(assume "xLeSy")
(use-with "RealRtLeSLe" (pt "x") (pt "y") "Rx" "Ry" "xLeSy")
(assert "y<+=x")
(intro 0)
(assume "n")
(inst-with-to "RealEqSElim" (pt "x") (pt "y") "EqS" "EqSProp")
(simprat "EqSProp")
(use "Truth")
(assume "yLeSx")
(use-with "RealRtLeSLe" (pt "y") (pt "x") "Ry" "Rx" "yLeSx")
;; Proof finished.
;; (cp)
(save "ReatRtEqSToEqCompat")

;; RealRtLe
(set-goal "all x,y(x<<=y -> RealRt x<<=RealRt y)")
(cases)
(assume "as" "M")
(cases)
(assume "bs" "N" "x<<=y")

(assert "RealRt(RealConstr as M)===cRLim
 ([n]RealRtSeq(RealConstr as M)(RealRtMod(RealConstr as M)(SZero(NatToPos n))))
 ([p] PosToNat(PosS p))")
(assert "Real(RealConstr as M)")
(autoreal)
(assume "Rx")
(inst-with-to "RealRtConvLim" (pt "RealConstr as M") "Rx" "RCLRt")
(inst-with-to "RealConvLimcRLimShiftModSZeroEq"
	      (pt "RealRt(RealConstr as M)")
	      (pt "RealRtSeq(RealConstr as M)")
	      (pt "RealRtMod(RealConstr as M)")
	      "RCLRt" "Hyp")
(use "Hyp")
(assume "RtxEq")

(assert "RealRt(RealConstr bs N)===
cRLim([n] RealRtSeq(RealConstr bs N)(RealRtMod(RealConstr bs N)
 (SZero(NatToPos n)))+(1#2**(NatToPos n)))([p]PosToNat(PosS(PosS p)))")

(assert "Real (RealConstr bs N)")
(autoreal)
(assume "Ry")

(inst-with-to "RealRtConvLim" (pt "RealConstr bs N") "Ry" "RCLRt")
(inst-with-to "RealConvLimcRLimShiftModSZeroPlusEq"
	      (pt "RealRt(RealConstr bs N)")
	      (pt "RealRtSeq(RealConstr bs N)")
	      (pt "RealRtMod(RealConstr bs N)")
	      "RCLRt" "Hyp")
(use "Hyp")
(assume "RtyEq")

(simpreal "RtyEq")
(simpreal "RtxEq")

(defnc "xs"
 "[n]RealRtSeq(RealConstr as M)(RealRtMod(RealConstr as M)(SZero(NatToPos n)))")
(simp "<-" "xsDef")
(defnc "ys" "[n]
       RealRtSeq(RealConstr bs N)(RealRtMod(RealConstr bs N)(SZero(NatToPos n)))
       +(1#2**(NatToPos n))")
(simp "<-" "ysDef")

(assert "RealConvLim xs(cRLim xs([p]PosToNat(PosS p)))([p]PosToNat(PosS p))")
(use "RealCompleteCor")
(simp "xsDef")
(use "RealConvLimToCauchy" (pt "RealRt(RealConstr as M)"))
(drop "RtxEq" "RtyEq")

(assert "Real (RealConstr as M)")
(autoreal)
(assume "Rx")

(inst-with-to "RealRtConvLim" (pt "RealConstr as M") "Rx" "RCLRt")
(inst-with-to "RealConvLimShiftModSZero"
	      (pt "RealRtSeq(RealConstr as M)")
	      (pt "RealRt(RealConstr as M)")
	      (pt "RealRtMod(RealConstr as M)")
	      "RCLRt" "Hyp")
(use "Hyp")
;; Assertion proved
(assume "RCLx1")

(assert "RealConvLim ys
 (cRLim ys([p]PosToNat(PosS(PosS p))))([p]PosToNat(PosS(PosS p)))")
(use "RealCompleteCor")
(simp "ysDef")
(use "RealConvLimToCauchy" (pt "RealRt(RealConstr bs N)"))
(drop "RtxEq" "RtyEq")

(assert "Real (RealConstr bs N)")
(autoreal)
(assume "Ry")

(inst-with-to "RealRtConvLim" (pt "RealConstr bs N") "Ry" "RCLRt")
(inst-with-to "RealConvLimShiftModSZeroPlus"
	      (pt "RealRtSeq(RealConstr bs N)")
	      (pt "RealRt(RealConstr bs N)")
	      (pt "RealRtMod(RealConstr bs N)")
	      "RCLRt" "Hyp")
(use "Hyp")
;; Assertion proved
(assume "RCLy1")

(drop "RtxEq" "RtyEq")
(use "RealConvLimLe" (pt "xs") (pt "ys") (pt "[p]PosToNat(PosS p)")
     (pt "[p]PosToNat(PosS(PosS p))"))
;; ?^73:all n xs n<<=ys n
(simp "xsDef")
(simp "ysDef")
(ng #t)
(assume "n")
(inst-with-to "RealConstrLeElim2" (pt "as") (pt " M") (pt "bs") (pt "N") "x<<=y"
	      "LeProp1")

(assert "as(M(SZero(SZero(NatToPos n))))<=
         bs(N(SZero(SZero(NatToPos n))))+(1#2**SZero(NatToPos n))")
(inst-with-to "LeProp1" (pt "PosPred(SZero(SZero(NatToPos n)))") "LeHyp")
(inst-with-to "PosS0RewRule" (pt "SZero(NatToPos n)") "Eq")

(assert "as(M(SZero(SZero(NatToPos n))))<=bs(N(SZero(SZero(NatToPos n))))+
             (1#2**PosPred(SZero(SZero(NatToPos n))))")
(simp "<-" "Eq")

(assert "(1#2**PosPred(PosS(PosPred(SZero(SZero(NatToPos n))))))=
         (1#2**PosPred(SZero(SZero(NatToPos n))))")
(simp "Eq")
(use "Truth")
(assume "Eq2")

(simp "Eq2")
(use "LeHyp")
(assume "LeHyp2")

(drop "Eq" "LeHyp")
(use "RatLeTrans"
(pt "bs(N(SZero(SZero(NatToPos n))))+
       (1#2**PosPred(SZero(SZero(NatToPos n))))"))
(use "LeHyp2")
(use "RatLeMonPlus")
(use "Truth")
(defnc "p" "SZero(NatToPos n)")
(simp "<-" "pDef")
(ng #t)
(simp "TwoExpPosLe")
(use "PosIdLePosPredSZero")
;; Assertion proven
(assume "Ineq")

;; 112
(use "RealLeTrans"
 (pt "RatRt(bs(N(SZero(SZero(NatToPos n))))+(1#2**SZero(NatToPos n)))"))
(use "RatRtLe")
(use "Ineq")
;; ?^114
(use "RealLeTrans"
 (pt "RatRt(bs(N(SZero(SZero(NatToPos n)))))+RatRt((1#2**SZero(NatToPos n)))"))
(use "RatRtPlusIneqCor")
;; ?^117
(use "RealLeMonPlusTwo")
(use "RealEqElim1")
(use "RealEqRefl")
(use "RatRtReal")
;; ?^119:RatRt(1#2**SZero(NatToPos n))<<=(1#2**(NatToPos n))
(defnc "p" "(NatToPos n)")
(simp "<-" "pDef")

(assert "(1#2**SZero p)=(1#2**p)*(1#2**p)")
(simp "SZeroPosPlus")
(simp "SZeroPosPlus")
(simp "<-" "SZeroPosPlus")
(ng #t)
(simp "PosExpTwoPosPlus")
(use "Truth")
(assume "pEq")
(simp "pEq")
(simpreal "RatRtIdSquared")
(use "RatLeToRealLe")
(use "Truth")
(use "Truth")
;; ?^74:RealConvLim xs(cRLim xs([p]PosToNat(PosS p)))([p]PosToNat(PosS p))
(use "RCLx1")
(use "RCLy1")
;; Proof finished
;; (cp)
(save "RealRtLe")

;; RealRtCompat
(set-goal "all x,y(x===y -> RealRt x===RealRt y)")
(assume "x" "y" "x=y")
(intro 0)
(use "RealRtLe")
(use "RealEqElim0")
(use "x=y")
;; ?^4:RealRt y<<=RealRt x
(use "RealRtLe")
(use "RealEqElim1")
(use "x=y")
;; Proof finished
;; (cp)
(save "RealRtCompat")

;; 2026-11-15.  Done up to this point

;; RealRtSquaredAbsId
(set-goal "all x(Real x -> RealRt(x*x)===abs x)")
(assume "x" "Rx")

(assert "RealRt(x*x)===RealRt(abs(x)*abs x)")
(use "RealRtCompat")
(simpreal "<-" "RealAbsTimes")
(simpreal "RealEqAbsId")
(use "RealEqRefl")
(autoreal)
(use "RealLeZeroSquare")
(autoreal)
;; Assertion proven.
(assume "RtEq")

(simpreal "RtEq")
(use "RealRtIdSquaredCor")
(use "RealLeZeroAbs")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealRtIdSquaredAbsId")

;; RealRtZeroLeS
(set-goal "all x(Real x -> 0<+= RealRt x)")
(cases)
(assume "as" "M" "Rx")
(intro 0)
(assume "n")
(ng #t)
(simp "RLimExFree")
(ng #t)
(defnc "m" "(RatRt(as n))mod(NatToPos n)")
(simp "<-" "mDef")
(cases (pt "as n"))
(cases)
(assume "p" "q" "asEq")
(ng #t)
(use "RatLeZeroTimes")
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(use "RatLtZeroUDiv")
(use "RatLtZeroPosRtR")
(strip)
(use "Truth")
(strip)
(use "Truth")
;; Proof finished
;; (cp)
(save "RealRtZeroLeS")

;; RealRtPlusIneq
(set-goal "all x,y(
 Real x -> Real y -> 0<<=x -> 0<<=y -> RealRt(x+y)<<=RealRt(x)+RealRt(y))")
(cases)
(assume "as" "M")
(cases)
(assume "bs" "N" "Rx" "Ry" "0<=x" "0<=y")
(inst-with-to "RealRtReal" (pt "RealConstr as M") "Rx" "RRtx")
(inst-with-to "RealRtReal" (pt "RealConstr bs N") "Ry" "RRty")
(use "RealLeSquareCancel")
(use "RealRtReal")
(autoreal)
;;
(use "RealRtZeroLeS")
(autoreal)
;;
(inst-with-to "RealRtZeroLeS" (pt "RealConstr as M") "Rx" "xLeS")
(inst-with-to "RealRtZeroLeS" (pt "RealConstr bs N") "Ry" "yLeS")
(intro 0)
(assume "n")
(inst-with-to "RealLeSElim"
 (pt "0") (pt "RealRt(RealConstr as M)") "xLeS" (pt "n") "xLeSProp")
(inst-with-to "RealLeSElim"
 (pt "0") (pt "RealRt(RealConstr bs N)") "yLeS" (pt "n") "yLeSProp")
(ng)
(simp "RLimExFree")
(simp "RLimExFree")
(ng #t)
(simp (pf "0=RatPlus 0 0"))
(use "RatLeMonPlus")
(assert "(RatRt(as n))seq((RatRt(as n))mod(NatToPos n))=
         (cRLim([n0]RatRt(as n0))([p]M(SZero p)))seq n")
(simp "RLimExFree")
(ng #t)
(use "Truth")
(assume "Eq1")
(simp "Eq1")
(use "xLeSProp")
(assert "(RatRt(bs n))seq((RatRt(bs n))mod(NatToPos n))=
         (cRLim([n0]RatRt(bs n0))([p]N(SZero p)))seq n")
(simp "RLimExFree")
(ng #t)
(use "Truth")
(assume "Eq1")
(simp "Eq1")
(use "yLeSProp")
(use "Truth")
;; 14
(simpreal "RealRtSquaredIdCor")
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RealTimesPlusDistr")
(simpreal "RealTimesPlusDistr")
(simpreal "RealRtSquaredIdCor")
(simpreal "RealRtSquaredIdCor")
(simpreal "<-" "RealPlusAssoc")
(use "RealLeMonPlusTwo")
(use "RealEqElim1")
(use "RealEqRefl")
(autoreal)
(simpreal "RealPlusAssoc")
(use "RealLeTrans" (pt "RealPlus 0 (RealConstr bs N)"))
(simpreal "RealZeroPlus")
(use "RealEqElim1")
(use "RealEqRefl")
(autoreal)

(use "RealLeMonPlusTwo")
(assert "0<<=RealRt(RealConstr as M)")
(use "RealLeSToLe")
(autoreal)
(use "RealRtZeroLeS")
(autoreal)
(assume "0LeRTas")
(assert "0<<=RealRt(RealConstr bs N)")
(use "RealLeSToLe")
(autoreal)
(use "RealRtZeroLeS")
(autoreal)
(assume "0LeRTbs")
(simpreal (pf "0===RealPlus 0 0"))
(use "RealLeMonPlusTwo")
(use "RealZeroLeToZeroLeTimes")
(use "0LeRTas")
(use "0LeRTbs")
(use "RealZeroLeToZeroLeTimes")
(use "0LeRTbs")
(use "0LeRTas")
(use "RealEqRefl")
(autoreal)
(use "RealEqElim1")
(use "RealEqRefl")
(autoreal)
(use "0<=y")
(autoreal)
(use "0<=x")
(autoreal)
(simpreal (pf "0===RealPlus 0 0"))
(use "RealLeMonPlusTwo")
(use "0<=x")
(use "0<=y")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealRtPlusIneq")

;; RealRtZeroEqS
(set-goal "RealRt 0 =+= 0")
(ng #t)
(simp "RLimExFree")
(intro 0)
(assume "n")
(ng #t)
(use "Truth")
;; Proof finished
;; (cp)
(save "RealRtZeroEqS")

;; RealRtZeroEq
(set-goal "RealRt 0===0")
(ng #t)
(use "RealEqSToEq")
(use "RealLimReal")
(intro 0)
(strip)
(ng #t)
(autoreal)
(intro 0)
(strip)
(use "Truth")
(intro 0)
(strip)
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
(inst-with-to "RealRtZeroEqS" "EqS")
(ng "EqS")
(use "EqS")
;; Proof finished
;; (cp)
(save "RealRtZeroEq")

;; RealRtNPosZeroId
(set-goal "all x(x<<=0 -> RealRt(x)===0)")
(assume "x" "x<=0")
(assert "Real x")
(realproof)
(assume "Rx")
(inst-with-to "RealRtReal" (pt "x") "Rx" "RRtx")
(intro 0)
(simpreal "<-" "RealRtZeroEq")
(use "RealRtLe")
(use "x<=0")
(use "RealLeSToLe")
(autoreal)
(use "RealRtZeroLeS")
(autoreal)
;; Proof finished.
;;(cp)
(save "RealRtNPosZeroId")

;; RealRtUMinusIneq
(set-goal "all x,y(0<<=y -> y<<=x ->
  RealRt x+ ~(RealRt y)<<=RealRt(x+ ~y))")
(assume "x" "y" "0<=y" "y<=x")

(assert "Real x")
(realproof)
(assume "Rx")
(assert "Real y")
(realproof)
(assume "Ry")

(inst-with-to "RealRtReal" (pt "x") "Rx" "RRtx")
(inst-with-to "RealRtReal" (pt "y") "Ry" "RRty")

(assert "Real(x+ ~y)")
(realproof)
(assume "RMinus")
(inst-with-to "RealRtReal" (pt "x+ ~y") "RMinus" "RRtM")
;; ?^17:RealRt x+ ~(RealRt y)<<=RealRt(x+ ~y)
(simpreal "RealPlusComm")
(use "RealLePlusRInv")
(autoreal)
(simpreal "RealPlusComm")
(use "RealLeTrans" (pt "RealRt(x+ ~y+y)"))
(use "RealEqElim0")
(use "RealRtCompat")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusZero")
(use "RealPlusCompat")
(simpreal "RealPlusZero")
(use "RealEqRefl")
(autoreal)
(simpreal "RealPlusComm")
(simpreal "RealPlusMinusZero")
(use "RealEqRefl")
(autoreal)
;; ?^28:RealRt(x+ ~y+y)<<=RealRt(x+ ~y)+RealRt y
(use "RealRtPlusIneq")
(autoreal)
(use "RealLePlusUMinusR")
(autoreal)
(ng #t)
(simpreal "RealPlusZero")
(use "y<=x")
(autoreal)
(use "0<=y")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealRtUMinusIneq")

;; RealRtAbsUMinusIneq
(set-goal "all x,y(0<<=x -> 0<<=y ->
  abs(RealRt x+ ~(RealRt y))<<=RealRt(abs(x+ ~y)))")
(assume "x" "y" "0<=x" "0<=y")

(assert "Real x")
(realproof)
(assume "Rx")
(assert "Real y")
(realproof)
(assume "Ry")

(inst-with-to "RealRtReal" (pt "x") "Rx" "RRtx")
(inst-with-to "RealRtReal" (pt "y") "Ry" "RRty")

(assert "Real(abs(x+ ~y))")
(realproof)
(assume "RMinus")
(inst-with-to "RealRtReal" (pt "abs(x+ ~y)") "RMinus" "RRtM")

(use "RealLeCasesStab" (pt "x") (pt "y"))
(use "RealLeStab")
(autoreal)
(assume "x<=y")

(simpreal "RealAbsPlusUMinus")
(simpreal "RealEqAbsId")
(use "RealLeTrans" (pt "RealRt(y+ ~x)"))
(use "RealRtUMinusIneq")
(use "0<=x")
(use "x<=y")
(use "RealRtLe")
(simpreal "RealAbsPlusUMinus")
(use "RealLeIdAbs")
(autoreal)
(simpreal "RealPlusComm")
(use "RealLePlusLInv")
(autoreal)
(simpreal "RealPlusZero")
(use "RealRtLe")
(use "x<=y")
(autoreal)
;; case y<=x
(assume "y<=x")
(simpreal "RealEqAbsId")
(use "RealLeTrans" (pt "RealRt(x+ ~y)"))
(use "RealRtUMinusIneq")
(use "0<=y")
(use "y<=x")
(use "RealRtLe")
(use "RealLeIdAbs")
(autoreal)
(simpreal "RealPlusComm")
(use "RealLePlusLInv")
(autoreal)
(simpreal "RealPlusZero")
(use "RealRtLe")
(use "y<=x")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealRtAbsUMinusIneq")

;; RatRtToRealRt
(set-goal "all a( RealRt a===RatRt a)")
(assume "a")
(ng #t)
(inst-with-to "RealConvLimcRLimEq" (pt "[n] RatRt a") (pt "RatRt a")
	      (pt "[p]Zero")
	      "Inst")
(ng "Inst")
(use "RealEqSym")
(use "Inst")
(intro 0)
(assume "n")
(use "RatRtReal")
(use "RatRtReal")
(intro 0)
(strip)
(use "Truth")
(intro 0)
(assume "p" "n" "nBd")
(ng #t)
(simpreal "RealPlusMinusZero")
(use "RatLeToRealLe")
(use "Truth")
(use "RatRtReal")
;; Proof finished.
;; (cp)
(save "RatRtToRealRt")

;; RealRtOneId
(set-goal "RealRt 1===1")
(simpreal "RatRtToRealRt")
(use "RatRtOneEqOne")
;; Proof finished.
;; (cp)
(save "RealRtOneId")

;; RealRtExp
(set-goal "all x(0<<=x -> all n RealRt(x**n)===RealRt(x)**n)")
(assume "x" "0Lex")
(ind)
(simp "RealExp0CompRule")
(simp "RealExp0CompRule")
(use "RealRtOneId")
;; Ind. step.
(assume "n" "IH")
(ng #t)
(simp "<-" "RealRt0CompRule")
(simp "<-" "RealRt0CompRule")
(simpreal "<-" "RealRtTimes")
(simpreal "IH")
(use "RealEqRefl")
(autoreal)
(use "0Lex")
(use "RealExpZeroLe")
(use "0Lex")
;; Proof finished.
;; (cp)
(save "RealRtExp")

