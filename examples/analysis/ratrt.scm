;; 2016-11-19.  analysis/ratrt.scm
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
(set! COMMENT-FLAG #t)
|#

(display "loading ratrt.scm ...") (newline)

;; We will define the square root of rationals using the square root
;; of positive numbers defined in posrt.scm

;; If we have a>0 we can picture a as (p#q) for some p,q, as follows 
;; by RatPosToQuotPos; in this case we can define the RatRt(a) as
;;               PosRt p*RealUDiv(PosRt q)1

;; If a<=0, we will simply define the square root as zero.

(add-program-constant "RatRt" (py "rat=>rea"))
(add-computation-rules
 "RatRt(IntP p#q)" "PosRt p*(RealUDiv(PosRt q)1)"
 "RatRt(IntZero#q)" "0"
 "RatRt(IntN p#q)" "0")

(deanimate-all)

;; RatRtTotal
(set-totality-goal "RatRt")
(fold-alltotal)
(cases)
(cases)
;; pos
(assume "p" "q")
;; ?_7:TotalRea(RatRt(p#q))
(simp "RatRt0CompRule")
(use "RealTimesTotal")
(use "PosRtTotal")
(use "TotalVar")
(use "RealUDivTotal")
(use "PosRtTotal")
(use "TotalVar")
(use "TotalVar")
;; zero
(strip)
(ng #t)
(use "TotalVar")
;; neg
(assume "p" "q")
(ng #t)
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; PosRtUDivReal
(set-goal "all p Real(RealUDiv(PosRt p)1)")
(assume "p")
(use "RealUDivReal")
(use "PosRtReal")
(use "RealPosToPosAbs")
(use "PosRtRealPosOne")
;; Proof finished
;; (cp)
(save "PosRtUDivReal")

;; RatRtReal
(set-goal "all a Real(RatRt a)")
(cases)
(cases)
;; pos
(assume "p" "q")
(simp "RatRt0CompRule")
(use "RealTimesReal")
(use "PosRtReal")
(use "PosRtUDivReal")
;; zero
(assume "q")
(ng #t)
(realproof)
;; neg
(assume "p" "q")
(ng #t)
(realproof)
;; Proof finished.
;; (cp)
(save "RatRtReal")

;; We will show several properties, that we have already proven for
;; positive number, for the new definiton RatRt:

;; We will show that for 0<=a, 0<=b it holds:
;;
;;    a==b -> Sqrt(a)===Sqrt(b)         RatRtCompat        (holds for all a,b)
;;    Sqrt(a)*Sqrt(a)===a               RatRtSquaredId
;;    Sqrt(a)*Sqrt(b)===Sqrt(a*b)       RatRtTimes
;;    Sqrt(a*a)===a                     RatRtIdSquared
;;    0<+= RatRt a                      RatRtZeroLeS
;;    abs(Sqrt(a))===Sqrt(a)            RatRtAbsId
;;    a<=b -> Sqrt(a)<<=Sqrt(b)         RatRtLe
;;    Sqrt 1===1                        RatRtOneEqOne
;;    1<=a -> Sqrt(a)<<=a               RatOneLeToRatRtLeId
;;    0<=a -> a<=b -> Sqrt(b)-Sqrt(a)<<=Sqrt(b-a)
;;    abs(Sqrt(b)-Sqrt(a))<<=Sqrt(abs(b-a))

;; RatRtCompatEqv
(set-goal "all a,b(a==b -> RatRt a===RatRt b)")
(cases)
(cases)
;; a=pos
(assume "p" "q")
(cases)
(cases)
(assume "p1" "q1" "Eq")
(ng "Eq")
(simp "RatRt0CompRule")
(simp "RatRt0CompRule")
(inst-with-to "PosRtReal" (pt "p") "RRtp")
(inst-with-to "PosRtReal" (pt "q") "RRtq")
(inst-with-to "PosRtReal" (pt "q1") "RRtq1")
(inst-with-to "PosRtReal" (pt "p1") "RRtp1")
(inst-with-to "PosRtUDivReal" (pt "q") "RUDivRtq")
(inst-with-to "PosRtUDivReal" (pt "p") "RUDivRtp")
(inst-with-to "PosRtRealPosOne" (pt "q") "posRtq")
(inst-with-to "PosRtRealPosOne" (pt "q1") "posRtq1")
(inst-with-to "PosRtReal" (pt "p1*q") "RRtp1q")
(inst-with-to "PosRtReal" (pt "p*q1") "RRtpq1")

(use "RealEqTimesCancelR" (pt "PosRt q") (pt "1"))
(autoreal)
(use "posRtq")
(simpreal "<-" "RealTimesAssoc")
(assert "RealUDiv(PosRt q)1*PosRt q===1")
(simpreal "RealTimesComm")
(use "RealTimesUDivR")
(autoreal)
(use "posRtq")
(autoreal)
(assume "Eq1")
(simpreal "Eq1")
(simpreal "RealTimesOne")
(simpreal "RealTimesComm")
(simpreal "RealTimesAssoc")

(assert "PosRt q*PosRt p1===PosRt (p1*q)")
(simpreal "RealTimesComm")
(use "PosRtTimes")
(autoreal)
(assume "Eq2")

(simpreal "Eq2")
(use "RealEqTimesCancelR" (pt "PosRt q1") (pt "1"))
(autoreal)
(use "posRtq1")
(simpreal "PosRtTimes")
(simpreal "<-" "RealTimesAssoc")

(assert "RealUDiv(PosRt q1)1*PosRt q1===1")
(simpreal "RealTimesComm")
(use "RealTimesUDivR")
(autoreal)
(use "posRtq1")
(autoreal)
(assume "Eq3")

(simpreal "Eq3")
(simpreal "RealTimesOne")
(simp "Eq")
(use "RealEqRefl")
(autoreal)
;; case b=0
(assume "p0" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; case b=neg
(assume "p0" "p1" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; 4
;; case a=0
(assume "q")
(cases)
(cases)
;; case b=pos
(assume "p" "p0" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; case b=0
(assume "p" "Useless")
(simp "RatRt1CompRule")
(simp "RatRt1CompRule")
(use "RealEqRefl")
(autoreal)
;; case b=neg
(assume "p" "p0" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; 5
;; case a=neg
(assume "p" "q")
(cases)
(cases)
;; case b=pos
(assume "p1" "q1" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; case b=0
(assume "p0" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; case b=neg
(assume "p1" "q1" "Eq")
(simp "RatRt2CompRule")
(simp "RatRt2CompRule")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RatRtCompatEqv")

;; RatRtSquaredId
(set-goal "all a(0<=a -> RatRt(a)*RatRt(a)===a)")
(cases)
(cases)
;; 3-5
;; pos
(assume "p" "q" "Useless")
(simp "RatRt0CompRule")
(simpreal "<-" "RealTimesAssoc")
(defnc "x" "PosRt p")
(simp "<-" "xDef")
(defnc "y" "PosRt q")
(simp "<-" "yDef")

(assert "Real(RealUDiv y 1)")
(simp "yDef")
(use "PosRtUDivReal")
(assume "RUDivy")

(assert "Real x")
(simp "xDef")
(use "PosRtReal")
(assume "Rx")

(assert "RealUDiv y 1*(x*RealUDiv y 1)===x*(RealUDiv y 1*RealUDiv y 1)")
(simpreal "RealTimesComm")
(simpreal "RealTimesAssoc")
(use "RealEqRefl")
(autoreal)
(assume "Eq")

(simpreal "Eq")
(simpreal "RealTimesAssoc")
(simp "xDef")
(simpreal "PosRtSquaredId")
(simpreal "<-" "RealUDivTimes")

(simp "yDef")
(assert "RealPos abs(PosRt q*PosRt q)(PosS(PosS(PosS(PosS(1+1)))))")
(use "RealPosToPosAbs")
(use "RealPosPosS")
(use "RealTimesReal")
(use "PosRtReal")
(use "PosRtReal")
(use "RealPosPosS")
(use "RealTimesReal")
(use "PosRtReal")
(use "PosRtReal")
(use "RealPosRealTimes")
(use "PosRtReal")
(use "PosRtReal")
(use "PosRtRealPosOne")
(use "PosRtRealPosOne")
(assume "Rpos")

(assert "RealUDiv(PosRt q*PosRt q)(PosS(PosS(PosS(PosS(1+1)))))===
         RealUDiv q(PosS(PosS(PosS(PosS(1+1)))))")
(use "RealUDivCompat")
(use "PosRtSquaredId")
(use "Rpos")
(use "RealPosToPosAbs")
(ng #t)
(use "Truth")
(assume "Eq1")
(drop "Eq" "Rpos")
(simpreal "Eq1")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
(use "RealPosToPosAbs")
(simp "yDef")
(use "PosRtRealPosOne")
(use "RealPosToPosAbs")
(simp "yDef")
(use "PosRtRealPosOne")
(simp "yDef")
(use "PosRtReal")
(simp "yDef")
(use "PosRtReal")
(use "RealTimesReal")
(realproof)
(realproof)
(realproof)
(realproof)
(use "RealTimesReal")
(use "PosRtReal")
(use "RealUDivReal")
(use "PosRtReal")
(use "RealPosToPosAbs")
(use "PosRtRealPosOne")
(use "RealUDivReal")
(use "PosRtReal")
(use "RealPosToPosAbs")
(use "PosRtRealPosOne")
(use "PosRtReal")
;; 4
;; case zero
(assume "q" "Useless")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; 5
;; case neg
(assume "p" "q" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "RatRtSquaredId")

;; RatRtTimes
(set-goal "all a,b(0<=a -> 0<=b -> RatRt a*RatRt b===RatRt(a*b))")
(cases)
(cases)
;; 3-5
;; case a=(p#q)
(assume "p" "q")
(cases)
(cases)
;; 8-10
;; case b=(p1#q1)
(assume "p1" "q1" "Useless1" "Useless2")
(simp "RatRt0CompRule")
(simp "RatRt0CompRule")
(simp (pf "(p#q)*(p1#q1)=(p*p1#q*q1)"))
(simp "RatRt0CompRule")

(inst-with-to "PosRtReal" (pt "p") "RRtp")
(inst-with-to "PosRtReal" (pt "q") "RRtq")
(inst-with-to "PosRtReal" (pt "p1") "RRtp1")
(inst-with-to "PosRtReal" (pt "q1") "RRtq1")
(inst-with-to "PosRtRealPosAbsOne" (pt "q") "posRtq")
(inst-with-to "PosRtRealPosAbsOne" (pt "q1") "posRtq1")
(inst-with-to "PosRtReal" (pt "p*p1") "RRtpp1")
(inst-with-to "PosRtReal" (pt "q*q1") "RRtqq1")
(inst-with-to "PosRtRealPosAbsOne" (pt "q*q1") "posRtqq1")

(assert "Real(RealUDiv(PosRt q1)1)")
(realproof)
(assume "RUDivRtq1")

(assert "Real(RealUDiv(PosRt q)1)")
(realproof)
(assume "RUDivRtq")

(assert "RealPos abs(PosRt q*PosRt q1) (PosS(PosS(PosS(PosS(1+1)))))")
(use "RealPosToPosAbs")
(use "RealPosPosS")
(realproof)
(use "RealPosPosS")
(realproof)
(use "RealPosRealTimes")
(autoreal)
(use "PosRtRealPosOne")
(use "PosRtRealPosOne")
(assume "posRtTimes")

(assert "RealPos abs(PosRt(q*q1))(PosS(PosS(PosS(PosS(1+1)))))")
(use "RealPosToPosAbs")
(use "PosRtRealPos")
(assume "posRtqq12")

(simpreal "<-" "RealTimesAssoc")
(simpreal (pf "PosRt p*(RealUDiv(PosRt q)1*(PosRt p1*RealUDiv(PosRt q1)1))
            ===PosRt p*PosRt p1*(RealUDiv(PosRt q)1*RealUDiv(PosRt q1)1)"))
(simpreal "PosRtTimes")
(simpreal "<-" "RealUDivTimes")
(simpreal "PosRtTimes")
(use "RealTimesCompat")
(use "RealEqRefl")
(autoreal)
(use "RealUDivCompatPos")
(autoreal)
(use "posRtqq12")
(use "posRtqq1")
(use "posRtq1")
(use "posRtq")
(autoreal)
;; ?^62:PosRt p*(RealUDiv(PosRt q)1*(PosRt p1*RealUDiv(PosRt q1)1))===
;;      PosRt p*PosRt p1*(RealUDiv(PosRt q)1*RealUDiv(PosRt q1)1)
(simpreal "<-" "RealTimesAssoc")
(use "RealTimesCompat")
(use "RealEqRefl")
(autoreal)
(simpreal "RealTimesAssoc")
(simpreal "RealTimesAssoc")
(use "RealTimesCompat")
(use "RealTimesComm")
(autoreal)
(use "RealEqRefl")
(autoreal)
(use "Truth")
;; 9
;; case b=zero
(assume "q1" "Useless" "Useless1")
(simp "RatRt1CompRule")
(simp (pf "(p#q)*(0#q1)=(0#q*q1)"))
(simp "RatRt1CompRule")
(use "RealTimesZero")
(use "RatRtReal")
(use "Truth")
;; 10
;; case b=neg
(assume "p0" "p1" "Useless" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; 4
;; case a=zero
(assume "q" "b" "Useless" "0<=b")

(assert "RatRt((0#q)*b)===RatRt 0")
(use "RatRtCompatEqv")
(simp "RatTimesComm")
(use "RatTimesZeroR")
(assume "Eq")

(inst-with-to "RatRtReal" (pt "b") "RRtb")
(inst-with-to "RatRtReal" (pt "(0#q)") "RRt0")
(simpreal "Eq")
(simp "RatRt1CompRule")
(simp "RatRt1CompRule")
(simpreal "RealTimesComm")
(use "RealTimesZero")
(autoreal)
;; 5
;; case a=neg
(assume "p" "p0" "b" "Absurd" "Useless")
(use "EfRealEq")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "RatRtTimes")

;; RatRtIdSquared
(set-goal "all a(0<=a -> RatRt(a*a)===a)")
(assume "a" "0<=a")
(simpreal "<-" "RatRtTimes")
(use "RatRtSquaredId")
(use "0<=a")
(use "0<=a")
(use "0<=a")
;; Proof finished.
;; (cp)
(save "RatRtIdSquared")

;; RatRtZeroLeS
(set-goal "all a 0<+=RatRt a")
(cases)
(cases)
;; 3-5
;; case a=(p#q)
(assume "p" "q")
(simp "RatRt0CompRule")
(intro 0)
(assume "n")
(ng #t)
(use "RatLeZeroTimes")
(use "RatLtToLe")
(use "RatLtZeroPosRtR")
(use "RatLtToLe")
(use "RatLtZeroUDiv")
(use "RatLtZeroPosRtR")
;; 4
;; case a=zero
(assume "p")
(simp "RatRt1CompRule")
(intro 0)
(assume "n")
(use "Truth")
;; 5
;; case a=neg
(assume "p" "q")
(intro 0)
(assume "n")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatRtZeroLeS")

;; RatRtAbsId
(set-goal "all a abs(RatRt a)===RatRt a")
(assume "a")
(use "RealEqAbsId")
(use "RealLeSToLe")
(realproof)
(use "RatRtReal")
(use "RatRtZeroLeS")
;; Proof finished.
;; (cp)
(save "RatRtAbsId")

;; RatRtLe
(set-goal "all a,b(a<=b -> RatRt a<<=RatRt b)")
(cases)
(cases)
;; 3-5
(assume "p" "q")
;; case a=pos
(cases)
(cases)
;; 8-10
;; case b=pos
(assume "p1" "q1" "Ineq")
(use "RealLeSquareCancel")
(use "RatRtReal")
(use "RatRtReal")
(use "RatRtZeroLeS")
(use "RatRtZeroLeS")
(inst-with-to "RatRtReal" (pt "(p#q)") "RRatpq")
(inst-with-to "RatRtReal" (pt "(p1#q1)") "RRatp1q1")
(inst-with-to "RatRtReal" (pt "(p*p#q*q)") "RRt1")

(assert "(p#q)*(p#q)=(p*p#q*q)")
(use "Truth")
(assume "Eq")

(inst-with-to "RatRtReal" (pt "(p1*p1#q1*q1)") "RRt2")
(assert "(p1#q1)*(p1#q1)=(p1*p1#q1*q1)")
(use "Truth")
(assume "Eq1")

(simpreal "RatRtTimes")
(simp "Eq")
(simpreal "RatRtTimes")
(simp "Eq1")
(simp "RatRt0CompRule")
(simp "RatRt0CompRule")
;; ?^40:PosRt(p*p)*RealUDiv(PosRt(q*q))1<<=PosRt(p1*p1)*RealUDiv(PosRt(q1*q1))1
(inst-with-to "PosRtRealPosAbsOne" (pt "q*q") "posAbsRtqq")
(inst-with-to "PosRtRealPosAbsOne" (pt "q1*q1") "posAbsRtq1q1")
(inst-with-to "PosRtReal" (pt "q*q") "RRtqq")
(inst-with-to "PosRtReal" (pt "q1*q1") "RRtq1q1")
(inst-with-to "PosRtReal" (pt "p*p") "RRtpp")
(inst-with-to "PosRtReal" (pt "p1*p1") "RRtp1p1")
(simpreal "PosRtIdSquared")

(assert "RealUDiv(PosRt(q*q))1===(1#q)")
(assert "RealPos q 1")
(use "Truth")
(assume "posq")

(simpreal "PosRtIdSquared")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
(assume "Eq2")
(simpreal "Eq2")
(simpreal "PosRtIdSquared")

(assert "RealPos q1 1")
(use "Truth")
(assume "posq1")

(simpreal "PosRtIdSquared")
(ng #t)
(use "RatLeToRealLe")
(use "Ineq")
(use "Truth")
(use "Truth")
(use "Truth")
(use "Truth")
;; 9
;; case b=zero
(assume "p0" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 10
;; case b=neg
(assume "p0" "q0" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 4
;; case a=zero
(assume "q")
(cases)
(cases)
;; 77-79
;; case b=pos
(assume "p1" "q1" "Useless")
(simp "RatRt1CompRule")
(use "RealLeSToLe")
(realproof)
(use "RatRtReal")
(use "RatRtZeroLeS")
;; 78
;; case b=zero
(assume "p" "Useless")
(simp "RatRt1CompRule")
(simp "RatRt1CompRule")
(use "RealEqElim1")
(use "RealEqRefl")
(autoreal)
;; 79
;; case b=neg
(assume "p" "q0" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 5
;; case a=neg
(assume "p" "q")
(cases)
(cases)
;; 94-96
;; case b=pos
(assume "p0" "q0" "Useless")
(simp "RatRt2CompRule")
(use "RealLeTrans" (pt "0"))
(use "RatLeToRealLe")
(use "Truth")
(use "RealLeSToLe")
(realproof)
(use "RatRtReal")
(use "RatRtZeroLeS")
;; 95
;; case b=zero
(assume "q0" "Useless")
(simp "RatRt2CompRule")
(simp "RatRt1CompRule")
(use "RatLeToRealLe")
(use "Truth")
;; 96
;; case b=neg
(assume "p1" "q1" "Useless")
(simp "RatRt2CompRule")
(simp "RatRt2CompRule")
(use "RatLeToRealLe")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatRtLe")

;; RatRtOneEqOne
(set-goal "RatRt 1===1")
(simp "RatRt0CompRule")
(inst-with-to "PosRtRealPosOne" (pt "1") "posRt1")
(assert "RealPos 1 1")
(use "Truth")
(assume "pos1")
(simpreal "PosRtOneEqOne")
(ng #t)
(use "RatEqvToRealEq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatRtOneEqOne")

;; RatOneLeToRatRtLeId
(set-goal "all a(1<=a -> RatRt a<<=a)")
(cases)
(cases)
;; 3-5
;; case a=pos
(assume "p" "q" "1<=a")
(use "RealLeSquareCancel")
(use "RatRtReal")
(realproof)
(use "RatRtZeroLeS")
(intro 0)
(assume "n")
(use "Truth")
(simpreal "RatRtSquaredId")
(use "RatLeToRealLe")
(ng #t)
(use "1<=a")
(use "Truth")
;; 4
;; case a=zero
(assume "p" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 5
;; case a=neg
(assume "p" "q" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; Proof finished.
;; (cp)
(save "RatOneLeToRatRtLeId")

;; RatRtAbsUMinusIneq
(set-goal
 "all a,b(0<=a -> 0<=b -> abs(RatRt b+ ~(RatRt a))<<=RatRt abs(b+ ~a))")
(cases)
(cases)
;; 3-5
;; case a=pos
(assume "p" "q")
(cases)
(cases)
;; 8-10
(assume "p1" "q1" "Useless1" "Useless2")
(cases (pt "(p#q)<=(p1#q1)"))
;; 12,12
(assume "Ineq")
(inst-with-to "RatRtLe" (pt "(p#q)") (pt "(p1#q1)") "Ineq" "RtLe")
(inst-with-to "RatRtReal" (pt "(p1#q1)") "RRtb")
(inst-with-to "RatRtReal" (pt "(p#q)") "RRta")
(inst-with-to "RatRtReal" (pt "abs((p1#q1)+ ~(p#q))") "RRtMinus")
(use "RealLeSquareCancel")
(autoreal)
;; ?^25:0<+=abs(RatRt(p1#q1)+ ~(RatRt(p#q)))
(intro 0)
(assume "n")
(ng #t)
(use "Truth")
;; ?^26:0<+=RatRt abs((p1#q1)+ ~(p#q))
(use "RatRtZeroLeS")
;; ?^27:abs(RatRt(p1#q1)+ ~(RatRt(p#q)))*abs(RatRt(p1#q1)+ ~(RatRt(p#q)))<<=
;;      RatRt abs((p1#q1)+ ~(p#q))*RatRt abs((p1#q1)+ ~(p#q))
(defnc "x" "RatRt(p#q)")
(simp "<-" "xDef")
(defnc "y" "RatRt(p1#q1)")
(simp "<-" "yDef")

(assert "Real x")
(simp "xDef")
(realproof)
(assume "Rx")

(assert "Real y")
(simp "yDef")
(realproof)
(assume "Ry")

(assert "x*x===(p#q)")
(simp "xDef")
(simpreal "RatRtSquaredId")
(use "RatEqvToRealEq")
(use "Truth")
(use "Truth")
(assume "xEq")

(assert "y*y===(p1#q1)")
(simp "yDef")
(simpreal "RatRtSquaredId")
(use "RatEqvToRealEq")
(use "Truth")
(use "Truth")
(assume "yEq")

(simpreal "RatRtSquaredId")
;; ?^69:abs(y+ ~x)*abs(y+ ~x)<<=abs((p1#q1)+ ~(p#q))

(assert "abs(y+ ~x)*abs(y+ ~x)
   ===(p1#q1)+ ~(y*x)+ ~(x*y)+(p#q)")
(simpreal "<-" "RealAbsTimes")
(simpreal "RealEqAbsId")
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RealTimesPlusDistr")
(simpreal "RealTimesPlusDistr")
(simpreal "yEq")
(simpreal "RealTimesIdUMinus")
(simpreal "RealTimesIdUMinus")
(simpreal "RealTimesUMinusId")
(simpreal "RealTimesUMinusId")
(simpreal "RealUMinusUMinus")
(simpreal "xEq")
(use "RealPlusAssoc")
(autoreal)
(use "RealLeZeroSquare")
(autoreal)
;; Assertion proved
(assume "Eq")

(simpreal "Eq")
;; ?^111: (p1#q1)+ ~(y*x)+ ~(x*y)+(p#q)<<=abs((p1#q1)+ ~(p#q))
(simp "RatAbsId")

(assert "(p1#q1)+ ~(y*x)+ ~(x*y)+(p#q)
      ===(p1#q1)+ ~(p#q)+(p#q)+(p#q)+ ~(y*x)+ ~(x*y)")
(simpreal "RealPlusComm")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealPlusCompat")
(simpreal "<-" "RatPlusRealPlus")
(use "RatEqvToRealEq")
(use "RatEqvSym")
(simp "RatPlusComm")
(simp "RatPlusAssoc")
(simp "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(simp-with "RatPlusComm" (pt "~(p#q)") (pt "(p#q)"))
(simprat (pf "(p#q)+ ~(p#q)==0"))
(use "Truth")
(ng #t)
(use "Truth")
(use "RealEqRefl")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Assertion proved
(assume "Eq2")

(drop "Eq")
(simpreal "Eq2")
(simpreal "<-" "RealPlusAssoc")
(simpreal "RatPlusRealPlus")
(simpreal "RatPlusRealPlus")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(use "RealLeTrans" (pt "RealPlus(p1#q1)~(p#q)+0"))
(use "RealLeMonPlusTwo")
(simpreal "<-" "RatPlusRealPlus")
(use "RatLeToRealLe")
(use "Truth")
(simpreal (pf "(p#q)+((p#q)+(~(y*x)+ ~(x*y)))===2*((p#q)+ ~(y*x))"))
(simpreal "RealTimesComm")
(use "RealLeTimesZero")
(simpreal "RealPlusComm")
(use "RealLePlusRInv")
(autoreal)
(simpreal "RealPlusZero")
(simpreal "<-" "RatRtSquaredId")
(simp "xDef")
(simp "yDef")
;; ?^185:RatRt(p#q)*RatRt(p#q)<<=RatRt(p1#q1)*RatRt(p#q)
(use "RealLeMonTimes")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(use "RtLe")
(use "Truth")
(autoreal)
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
(simpreal "RealTimesPlusDistr")
(simpreal (pf "RealTimes 2(p#q)===RealPlus (p#q) (p#q)"))
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RatEqvToRealEq")
(use "Truth")
(use "RealPlusCompat")
(use "RatEqvToRealEq")
(use "Truth")
(simpreal (pf "2===(RealPlus 1 1)"))
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RealOneTimes")
(simpreal "RealTimesComm")
(use "RealEqRefl")
(autoreal)
(ng #t)
(use "RealEqRefl")
(autoreal)
(use "RatEqvToRealEq")
(simp "SZeroPosPlus")
(simp "<-" "PosTimesPlusDistrLeft")
(use "Truth")
(autoreal)
(simpreal "RealPlusZero")
(simpreal "<-" "RatPlusRealPlus")
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
(use "RatLeToZeroLeUMinus")
(use "Ineq")
(simp "RatAbsId")
(use "RatLeToZeroLeUMinus")
(use "Ineq")
(use "RatLeToZeroLeUMinus")
(use "Ineq")
;; 13
;; Case b<=a
(assume "a!<=b")
(inst-with-to "RatNotLeToLt" (pt "(p#q)") (pt "(p1#q1)") "a!<=b" "IneqLt")
(drop "a!<=b")
(inst-with-to "RatLtToLe" (pt "(p1#q1)") (pt "(p#q)") "IneqLt" "Ineq")
(inst-with-to "RatRtReal" (pt "(p1#q1)") "RRtb")
(inst-with-to "RatRtReal" (pt "(p#q)") "RRta")
(inst-with-to "RatRtReal" (pt "abs((p1#q1)+ ~(p#q))") "RRtMinus")
(inst-with-to "RatRtReal" (pt "abs((p#q)+ ~(p1#q1))") "RRtMinus2")
(inst-with-to "RatRtLe" (pt "(p1#q1)") (pt "(p#q)") "Ineq" "RtLe")
(simpreal "RealAbsPlusUMinus")

(assert "abs((p1#q1)+ ~(p#q))=abs((p#q)+ ~(p1#q1))")
(use "RatAbsPlusUMinus")
(assume "RatEq")

(simp "RatEq")
(defnc "x" "RatRt(p#q)")
(simp "<-" "xDef")
(defnc "y" "RatRt(p1#q1)")
(simp "<-" "yDef")

(assert "Real x")
(simp "xDef")
(realproof)
(assume "Rx")

(assert "Real y")
(simp "yDef")
(realproof)
(assume "Ry")
(assert "x*x===(p#q)")
(simp "xDef")
(simpreal "RatRtSquaredId")
(use "RatEqvToRealEq")
(use "Truth")
(use "Truth")
(assume "xEq")

(assert "y*y===(p1#q1)")
(simp "yDef")
(simpreal "RatRtSquaredId")
(use "RatEqvToRealEq")
(use "Truth")
(use "Truth")
(assume "yEq")
;; ?^293:abs(x+ ~y)<<=RatRt abs((p#q)+ ~(p1#q1))
(use "RealLeSquareCancel")
(autoreal)
;; ?^296: 0<+=abs(x+ ~y)
(intro 0)
(assume "n")
(simp "xDef")
(simp "yDef")
(ng #t)
(use "Truth")
;; ?^297: 0<+=RatRt abs((p#q)+ ~(p1#q1))
(use "RatRtZeroLeS")
;; ?^299:abs(x+ ~y)*abs(x+ ~y)<<=
;;      RatRt abs((p#q)+ ~(p1#q1))*RatRt abs((p#q)+ ~(p1#q1))
(simpreal "RatRtSquaredId")

(assert "abs(x+ ~y)*abs(x+ ~y)===(p#q)+ ~ (x*y)+ ~(y*x)+(p1#q1)")
(simpreal "<-" "RealAbsTimes")
(simpreal "RealEqAbsId")
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RealTimesPlusDistr")
(simpreal "RealTimesPlusDistr")
(simpreal "xEq")
(simpreal "RealTimesIdUMinus")
(simpreal "RealTimesIdUMinus")
(simpreal "RealTimesUMinusId")
(simpreal "RealTimesUMinusId")
(simpreal "RealUMinusUMinus")
(simpreal "yEq")
(use "RealPlusAssoc")
(autoreal)
(use "RealLeZeroSquare")
(autoreal)
;; Assertion proved
(assume "Eq")

(simpreal "Eq")
;; ?^345:(p#q)+ ~(x*y)+ ~(y*x)+(p1#q1)<<=
;;      RatRt abs((p#q)+ ~(p1#q1))*RatRt abs((p#q)+ ~(p1#q1))
(simp "RatAbsId")

(assert "(p#q)+ ~(x*y)+ ~(y*x)+(p1#q1)
 ===(p#q)+ ~(p1#q1)+(p1#q1)+(p1#q1)+ ~(x*y)+ ~(y*x)")
(simpreal "RealPlusComm")
(simpreal "RealPlusAssoc")
(simpreal "RealPlusAssoc")
(use "RealPlusCompat")
(use "RealPlusCompat")
(simpreal "<-" "RatPlusRealPlus")
(use "RatEqvToRealEq")
(use "RatEqvSym")
(simp "RatPlusComm")
(simp "RatPlusAssoc")
(simp "RatPlusAssoc")
(simp "<-" "RatPlusAssoc")
(simp-with "RatPlusComm" (pt "~(p1#q1)") (pt "(p1#q1)"))
(simprat (pf "(p1#q1)+ ~(p1#q1)==0"))
(use "Truth")
(ng #t)
(use "Truth")
(use "RealEqRefl")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Assertion proved
(assume "Eq2")

(drop "Eq")
(simpreal "RatRtSquaredId")
(simpreal "Eq2")
(simpreal "<-" "RealPlusAssoc")
(simpreal "RatPlusRealPlus")
(simpreal "RatPlusRealPlus")
(simpreal "<-" "RealPlusAssoc")
(simpreal "<-" "RealPlusAssoc")
(use "RealLeTrans" (pt "RealPlus(p#q)~(p1#q1)+0"))
(use "RealLeMonPlusTwo")
(simpreal "<-" "RatPlusRealPlus")
(use "RatLeToRealLe")
(use "Truth")
(simpreal (pf "(p1#q1)+((p1#q1)+(~(x*y)+ ~(y*x)))===2*((p1#q1)+ ~(x*y))"))
(simpreal "RealTimesComm")
(use "RealLeTimesZero")
(simpreal "RealPlusComm")
(use "RealLePlusRInv")
(autoreal)
(simpreal "RealPlusZero")
(simpreal "<-" "RatRtSquaredId")
(simp "xDef")
(simp "yDef")
;; ?^420:RatRt(p1#q1)*RatRt(p1#q1)<<=RatRt(p#q)*RatRt(p1#q1)
(use "RealLeMonTimes")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(use "RtLe")
(use "Truth")
(autoreal)
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
(simpreal "RealTimesPlusDistr")
(simpreal (pf "RealTimes 2(p1#q1)===RealPlus (p1#q1) (p1#q1)"))
(simpreal "<-" "RealPlusAssoc")
(use "RealPlusCompat")
(use "RatEqvToRealEq")
(use "Truth")
(use "RealPlusCompat")
(use "RatEqvToRealEq")
(use "Truth")
(simpreal (pf "2===(RealPlus 1 1)"))
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RealOneTimes")
(simpreal "RealTimesComm")
(use "RealEqRefl")
(autoreal)
(ng #t)
(use "RealEqRefl")
(autoreal)
(use "RatEqvToRealEq")
(simp "SZeroPosPlus")
(simp "<-" "PosTimesPlusDistrLeft")
(use "Truth")
(autoreal)
(simpreal "RealPlusZero")
(simpreal "<-" "RatPlusRealPlus")
(use "RatLeToRealLe")
;; ?^464:(p#q)+ ~(p1#q1)<=(p1#q1)+ ~(p#q)
(use "Truth")
(autoreal)
(use "RatLeToZeroLeUMinus")
(use "Ineq")
(simp "RatAbsId")
(use "RatLeToZeroLeUMinus")
(use "Ineq")
(use "RatLeToZeroLeUMinus")
(use "Ineq")
(autoreal)
;; 9
;; case b=0
(assume "q1" "Useless1" "Useless2")
(simp "RatRt1CompRule")

(assert "(0#q1)+ ~(p#q)== ~(p#q)")
(use "Truth")
(assume "RatEq")

(assert "abs((0#q1)+ ~(p#q))==(p#q)")
(simprat "RatEq")
(use "Truth")
(assume "RatEq2")

(inst-with-to "RatRtCompatEqv"
 (pt "abs((0#q1)+ ~(p#q))") (pt "(p#q)") "RatEq2" "Hyp")
(simpreal "Hyp")
(defnc "x" "RatRt(p#q)")
(simp "<-" "xDef")

(assert "Real x")
(simp "xDef")
(use "RatRtReal")
(assume "Rx")

(simpreal "RealAbsPlusUMinus")
(ng #t)
(simpreal "RealPlusZero")
(use "RealLeAbsId")
(use "RealLeSToLe")
(autoreal)
(simp "xDef")
(use "RatRtZeroLeS")
(autoreal)
;; 10
;; case b= neg
(assume "p0" "p1" "Useless" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 4
;; case a=0
(assume "q" "b" "Useless" "0<=b")
(simp "RatRt1CompRule")
(ng #t)
(inst-with-to "RatRtReal" (pt "abs(b+(0#q))") "RRt2")
(inst-with-to "RatRtReal" (pt "b") "RRtb")
(simpreal "RealPlusZero")

(assert "RatRt abs(b+ (0#q))===RatRt b")
(use "RatRtCompatEqv")
(simp "RatAbsId")
(use "RatPlusZero")
(simprat "RatPlusZero")
(use "0<=b")
(assume "Eq")

(simpreal "Eq")
(use "RealLeAbsId")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(autoreal)
;; 5
;; case a=neg
(assume "p" "q" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; Proof finished
;; (cp)
(save "RatRtAbsUMinusIneq")

;; RatRtAbsUMinusNeg1Ineq
(set-goal "all a,b(a<0 -> 0<=b -> abs(RatRt b+ ~(RatRt a))<<=RatRt abs(b+ ~a))")
(cases)
(cases)
;; 3-5
;; case a neg
(assume "p" "q" "b" "Absurd" "0<=b")
(use "EfRealLe")
(use "Absurd")
;; 4
;; case a=0
(assume "p" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 5
;; case a neg
(assume "p" "q")
(assume "b" "Useless" "0<=b")
(simp "RatRt2CompRule")
(ng #t)
(inst-with-to "RatRtReal" (pt "b") "RRtb")
(inst-with-to "RatRtReal" (pt "abs(b+(p#q))") "RRtbPlus")
(simpreal "RealPlusZero")
(simpreal "RealEqAbsId")
(use "RatRtLe")
(simp "RatAbsId")
(use "Truth")
(use "RatLeTrans" (pt "b"))
(use "0<=b")
(use "Truth")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(autoreal)
;; Proof finished.
;; (cp)
(save "RatRtAbsUMinusNeg1Ineq")

;; RatRtAbsUMinusNeg2Ineq
(set-goal "all a,b(a<0 -> b<0 -> abs(RatRt b+ ~(RatRt a))<<=RatRt abs(b+ ~a))")
(cases)
(cases)
;; 3-5
;; case a neg
(assume "p" "q" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 4
;; case a=0
(assume "p" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 5
;; case a pos
(assume "p" "q")
(cases)
(cases)
;; 12-14
;; case b neg
(assume "p0" "q0" "Useless" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 13
;; case b=0
(assume "p0" "Useless" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 14
;; case b neg
(assume "p0" "q0" "Useless1" "Useless2")
(ng #t)
(use "RealLeSToLe")
(realproof)
(use "RatRtReal")
(use "RatRtZeroLeS")
;; Proof finished.
;; (cp)
(save "RatRtAbsUMinusNeg2Ineq")

;; RatRtAbsUMinusIneqCor
(set-goal "all a,b abs(RatRt b+ ~(RatRt a))<<=RatRt abs(b+ ~a)")
(assume "a" "b")
(cases (pt "0<=b"))
;; 3,4
(cases (pt "0<=a"))
;; 5,6
(use "RatRtAbsUMinusIneq")
;; 6
(assume "0!<=a")
(use "RatRtAbsUMinusNeg1Ineq")
(use "RatNotLeToLt")
(use "0!<=a")
;; 4
(assume "0!<=b")
(inst-with-to "RatRtReal" (pt "abs(b+ ~a)") "RRtab")
(simpreal "RealAbsPlusUMinus")
(simp "RatAbsPlusUMinus")
(cases (pt "0<=a"))
;; 17,18
(use "RatRtAbsUMinusNeg1Ineq")
(use "RatNotLeToLt")
(use "0!<=b")
;; 18
;; a,b neg
(assume "0!<=a")
(use "RatRtAbsUMinusNeg2Ineq")
(use "RatNotLeToLt")
(use "0!<=b")
(use "RatNotLeToLt")
(use "0!<=a")
(use "RatRtReal")
(use "RatRtReal")
;; Proof finished.
;; (cp)
(save "RatRtAbsUMinusIneqCor")

;; RatRtPlusIneq
(set-goal "all a,b(0<=a -> 0<=b -> RatRt(a+b)<<=RatRt a+RatRt b)")
(assume "a" "b" "0<=a" "0<=b")
(inst-with-to "RatRtReal" (pt "a+b") "RRtab")
(inst-with-to "RatRtReal" (pt "a") "RRta")
(inst-with-to "RatRtReal" (pt "b") "RRtb")
(use "RealLeSquareCancel")
(autoreal)

(use "RatRtZeroLeS")
(use "RealZeroLeSPlus")
(use "RatRtZeroLeS")
(use "RatRtZeroLeS")
(simpreal "RatRtSquaredId")
(simpreal "RealTimesPlusDistr")
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RealTimesPlusDistrLeft")
(simpreal "RatRtSquaredId")
(simpreal "RatRtSquaredId")
(simpreal "RatPlusRealPlus")
(use "RealLeMonPlusTwo")
(simpreal "<-" "RealPlusZero")
(use "RealLeMonPlusTwo")
(simpreal "RealPlusZero")
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
(use "RealZeroLeToZeroLeTimes")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(autoreal)

(simpreal "<-" "RealZeroPlus")
(use "RealLeMonPlusTwo")
(use "RealZeroLeToZeroLeTimes")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(use "RatLeToRealLe")
(use "Truth")
(autoreal)
(use "0<=b")
(use "0<=a")
(autoreal)
(use "RatLeTrans" (pt "a+0"))
(use "0<=a")
(use "RatLeMonPlus")
(use "Truth")
(use "0<=b")
;; Proof finished.
;; (cp)
(save "RatRtPlusIneq")

;; RatRtPlusNeg1Ineq
(set-goal "all a,b(a<0 -> 0<=b -> RatRt(a+b)<<=RatRt a+RatRt b)")
(cases)
(cases)
;; 3-5
(assume "p" "q" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 4
(assume "p" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 5
(assume "p" "q" "b" "Useless" "0<=b")
(cases (pt "0<=(IntN p#q)+b"))
;; 11,12
(assume "0<=a+b")
(simp "RatRt2CompRule")
(inst-with-to "RatRtReal" (pt "(IntN p#q)+b") "RRtPlus")
(inst-with-to "RatRtReal" (pt "b") "RRtb")
(simpreal "RealZeroPlus")
(use "RatRtLe")
(use "RatLeTrans" (pt "0+b"))
(use "RatLeMonPlus")
(use "RatLtToLe")
(use "Truth")
(use "Truth")
(use "Truth")
(autoreal)
;; 12
(assume "LeF")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "(IntN p#q)+b") "LeF" "ZeroLt")
(cases (pt "(IntN p#q)+b"))
(cases)
;; 31-33
(assume "p1" "q1" "EqH")
(use "EfRealLe")

(assert "(p1#q1)<0")
(simp "<-" "EqH")
(use "ZeroLt")
(assume "NegH")

(use "NegH")
;; 32
(assume "q1" "EqH")

(assert "(0#q1)<0")
(simp "<-" "EqH")
(use "ZeroLt")
(assume "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 33
(assume "p1" "q1" "EqH")
(simp "RatRt2CompRule")
(simp "RatRt2CompRule")
(drop "LeF" "EqH")
(inst-with-to "RatRtReal" (pt "b") "RRtb")
(simpreal "RealZeroPlus")
(use "RealLeSToLe")
(autoreal)
(use "RatRtZeroLeS")
(autoreal)
;; Proof finished.
;; (cp)
(save "RatRtPlusNeg1Ineq")

;; RatRtPlusNeg2Ineq
(set-goal "all a,b(a<0 -> b<0 -> RatRt(a+b)<<=RatRt a+RatRt b)")
(cases)
(cases)
;; 3-5
(assume "p" "q" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 4
(assume "p" "b" "Absurd" "Useless")
(use "EfRealLe")
(use "Absurd")
;; 5
(assume "p" "q")
(cases)
(cases)
;; 12-14
(assume "p1" "q1" "Useless" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 13
(assume "p1" "Useless" "Absurd")
(use "EfRealLe")
(use "Absurd")
;; 14
(assume "p1" "q1" "Useless1" "Useless2")
(ng #t)
(use "RatLeToRealLe")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatRtPlusNeg2Ineq")

;; RatRtPlusIneqCor
(set-goal "all a,b RatRt(a+b)<<=RatRt a+RatRt b")
(assume "a" "b")
(cases (pt "0<=b"))
;; 3,4
(cases (pt "0<=a"))
;; 5,6
(use "RatRtPlusIneq")
(assume "aLeF")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "a") "aLeF" "aLt")
(use "RatRtPlusNeg1Ineq")
(use "aLt")
;; 4
(assume "bLeF")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "b") "bLeF" "bLt")
(cases (pt "0<=a"))
;; 14,15
(assume "Lea")
(simp "RatPlusComm")
(inst-with-to "RatRtReal" (pt "a") "RRta")
(inst-with-to "RatRtReal" (pt "b") "RRtb")
(inst-with-to "RatRtReal" (pt "b+a") "RRtPlus")
(simpreal "RealPlusComm")
(use "RatRtPlusNeg1Ineq")
(auto)
;; 15
(assume "aLeF")
(inst-with-to "RatNotLeToLt" (pt "0") (pt "a") "aLeF" "aLt")
(use "RatRtPlusNeg2Ineq")
(auto)
;; Proof finished.
;; (cp)
(save "RatRtPlusIneqCor")

;; PosRtToRatRtEqSeq
(set-goal "all p,n (PosRt p)seq n=(RatRt p) seq n")
(assume "p" "n")
(ng #t)
(assert "all m PosRtR 1 m =1")
(ind)
(use "Truth")
(assume "m" "IH")
(ng #t)
(simp "IH")
(ng #t)
(use "Truth")
(assume "Hyp")
(simp "Hyp")
(ng #t)
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtToRatRtEqSeq")

;; PosRtRatRtEq
(set-goal "all p PosRt p===RatRt p")
(assume "p")
(use "RealEqSToEq")
(use "PosRtReal")
(use "RatRtReal")
(intro 0)
(assume "n")
(simp "PosRtToRatRtEqSeq")
(use "Truth")
;; Proof finished.
;; (cp)
(save "PosRtToRatRtEq")
 
;; RatRtNegZeroId
(set-goal "all a(a<0 -> RatRt a===0)")
(cases)
(cases)
(strip)
(use "EfRealEq")
(use 1)
(strip)
(use "EfRealEq")
(use 1)
(assume "p" "q" "Useless")
(ng #t)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RatRtNegZeroId")

;; RatRtNPosZeroId
(set-goal "all a(a<=0 -> RatRt a===0)")
(cases)
(cases)
;; 3-5
(assume "p" "q" "Absurd")
(use "EfRealEq")
(use "Absurd")
;; 4
(assume "q" "Useless")
(ng #t)
(use "RealEqRefl")
(autoreal)
;; 5
(assume "p" "q" "Useless")
(ng #t)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RatRtNPosZeroId")

