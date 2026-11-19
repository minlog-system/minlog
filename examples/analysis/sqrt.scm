;; 2016-11-19.  analysis/sqrt.scm
;; New file written by Franziskus Wiesnet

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
(remove-var-name "k" "i" "j" "ml" "ij")
(add-var-name "k" "i" "j" (py "int"))
(set! COMMENT-FLAG #t)
|#

(display "loading sqrt.scm ...") (newline)

;; Definition of RatSqrt
(add-program-constant "RatSqrt" (py "pos=>rat=>rat"))
(add-computation-rules
 "RatSqrt q(p0#p1)"
 "([q0](PosMonMax([q1]p1*(PosSquare q1)<=p0*(PosSquare q0))
                 (PosLog(p0*q0)+1))#q0)
  (p0*p1*2**(q+2))"
 "RatSqrt q(0#p)" "0#1"
 "RatSqrt q(IntN p0#p1)" "0#1")

(set-totality-goal "RatSqrt")
(fold-alltotal)
(assume "q")
(fold-alltotal)
(cases)
(cases)
;; 6-8
(assume "p0" "p1")
(use "TotalVar")
;; 7
(assume "p")
(use "TotalVar")
;; 8
(assume "p0" "p1")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

#|
;; Examples:
(pp (nt (pt "RatSqrt 1(4#1)")))
;; 64#32
(pp (nt (pt "RatSqrt 5(4#1)")))
;; 1024#512
(pp (nt (pt "RatSqrt 9(1#2)")))
;; 2896#4096
;; (/ 2896 4096) returns 181/256
(pp (nt (pt "RatSqrt 4(2#3)")))
;; 313#384
;; (- (/ 2 3) (* (/ 313 384) (/ 313 384)))
;; 335/147456
|#

;; RatSqrtNonNeg
(set-goal "all q,a 0<=RatSqrt q a")
(assume "q")
(cases)
(cases)
(auto)
;; Proof finished.
;; (cp)
(save "RatSqrtNonNeg")

;; RatSquare as abbreviation
(add-program-constant "RatSquare" (py "rat=>rat"))
(add-computation-rules "RatSquare a" "a*a")

(set-totality-goal "RatSquare")
(fold-alltotal)
(assume "a")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; RatSquareLeMon
(set-goal "all a,b(0<=a -> a<=b -> RatSquare a<=RatSquare b)")
(ng)
(assume "a" "b" "0<=a" "a<=b")
(use "RatLeMonTimesTwo")
(auto)
;; Proof finished.
;; (cp)
(save "RatSquareLeMon")

(set-goal "all p,q RatSquare(p#q)=(PosSquare p#PosSquare q)")
(assume "p" "q")
(use "Truth")
;; Proof finished.
;; (cp)
(add-rewrite-rule "RatSquare(p#q)" "PosSquare p#PosSquare q")

;; RatLeMonSquareInv
(set-goal "all a,b(0<=a -> 0<=b -> RatSquare a<=RatSquare b -> a<=b)")
(cases)
(cases)
;; 3-5
(assume "p0" "p1")
(cases)
(cases)
;; 8-10
(assume "q0" "q1" "Useless1" "Useless2")
(drop "Useless1" "Useless2")
(ng)
(simp (pf "p0*p0*q1*q1=PosSquare(p0*q1)"))
(simp (pf "q0*q0*p1*p1=PosSquare(q0*p1)"))
(use "PosLeMonSquareInv")
(ng)
(simp (pf "q0*q0*p1*p1=q0*(p1*q0)*p1"))
(use "Truth")
(use "PosTimesCompat")
(simp "<-" "PosTimesAssoc")
(use "PosTimesCompat")
(use "Truth")
(use "PosTimesComm")
(use "Truth")
(ng)
(simp (pf "p0*q1*p0*q1=p0*(q1*p0)*q1"))
(use "PosTimesCompat")
(simp "<-" "PosTimesAssoc")
(use "PosTimesCompat")
(use "Truth")
(use "PosTimesComm")
(use "Truth")
(use "Truth")
;; 9
(search)
;; 10
(search)
;; 4
(assume "p")
(cases)
(cases)
;; 36-38
(auto)
;; 5
(assume "p0" "p1")
(cases)
(cases)
;; 41-43
(auto)
;; 43
(ng)
(assume "q0" "q1" 1 2 3)
(use "EfqAtom")
(use 1)
;; Proof finished.
;; (cp)
(save "RatLeMonSquareInv")

;; RatLeAbsSquare
(set-goal "all a,b(
     0<=a -> 0<=b -> RatSquare abs(a+ ~b)<=abs(RatSquare a+ ~(RatSquare b)))")
(assume "a" "b" "0<=a" "0<=b")
(ng)
(simprat "RatThirdBinom")
(simp "RatAbsTimes")
(ng)
(simp "RatLeMonTimes")
;; 7-9
(use "Truth")
;; 9
(simp (pf "abs(a+b)=a+b"))
(use "RatLeAbs")
(ng)
(use "RatLeTrans" (pt "~0"))
(simp "<-" "RatLeUMinus")
(use "0<=b")
(use "0<=b")
(ng)
(use "RatLeTrans" (pt "~0"))
(simp "<-" "RatLeUMinus")
(use "0<=a")
(use "0<=a")
(use "RatAbsId")
(use "RatLeTrans" (pt "(0#1)+(0#1)"))
(use "Truth")
(use "RatLeMonPlus")
(use "0<=a")
(use "0<=b")
;; 8
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatLeAbsSquare")

;; RatSqrtPropAux
(set-goal "all p1,q0,p0,n(
     p1<=q0 -> 
     p1*PosSquare(PosMonMax([q]p1*PosSquare q<=p0*PosSquare q0)n)<=
     p0*PosSquare q0)")
(assume "p1" "q0" "p0" "n" "p1<=q0")
(use-with "PosMonMaxProp"
 (pt "[q1]p1*PosSquare q1<=p0*PosSquare q0") (pt "n") "?")
(ng #t)
(use "PosLeTrans" (pt "1*q0"))
(use "p1<=q0")
(use "PosLeMonTimes")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RatSqrtPropAux")

;; RatSqrtProp
(set-goal "all q,a(0<=a -> RatSquare(RatSqrt q a)<=a)")
(assume "q")
(cases)
(cases)
;; 4-6
(assume "p0" "p1" "LeH")
(simp "RatSqrt0CompRule")
(bpe-ng)
(simp "RatSquare0RewRule")
(simp "RatLe0CompRule")
(simp "IntTimes2CompRule")
(simp "IntTimes2CompRule")
(simp "IntLe4CompRule")
(simp "PosTimesComm")
(use "RatSqrtPropAux")
(use "PosLeTrans" (pt "1*p1*1"))
(use "Truth")
(use "PosLeMonTimes")
(use "PosLeMonTimes")
(auto)
;; Proof finished.
;; (cp)
(save "RatSqrtProp")

;; RatSqrtMaxProp
(set-goal "all q,a RatSquare(RatSqrt q a)<=0 max a")
(assume "q")
(cases)
(cases)
;; 4-6
(assume "p0" "p1")
(simp "RatMax0CompRule")
(simp "IntTimes0CompRule")
(simp "IntTimes2CompRule")
(simp "IntLe3CompRule")
(simp "IfFalse")
(use "RatSqrtProp")
(auto)
;; Proof finished
;; (cp)
(save "RatSqrtMaxProp")

;; RatSqrtNegPropAux
(set-goal "all p0,q0,p1,n(
     p0*PosSquare q0<p1*PosSquare(2**n) -> 
     p0*PosSquare q0<
     p1*PosSquare(PosMonMax([q]p1*PosSquare q<=p0*PosSquare q0)n+1))")
(assume "p0" "q0" "p1" "n" "LtH")
(use "PosNotLeToLt")
(use "NegToNot")
(use-with "PosMonMaxNegProp"
	   (pt "[q]p1*PosSquare q<=p0*PosSquare q0")
	   (pt "n")
	   "?"
	   "?"
	   (pt "PosMonMax([q1]p1*PosSquare q1<=p0*PosSquare q0)n+1")
	   "Truth")
;; 5,6
(use "NotToNeg")
(bpe-ng)
(assume "LeH")
(assert "p0*PosSquare q0<p0*PosSquare q0")
(use "PosLtLeTrans" (pt "p1*PosSquare(2**n)"))
(use "LtH")
(use "LeH")
(search)
;; 6
(search)
(bpe-ng)
(assume "p" "q" "p<=q" "LeH")
(use "PosLeTrans" (pt "p1*PosSquare q"))
(use "PosLeMonTimes")
(use "Truth")
(use "PosLeMonTimes")
(use "p<=q")
(use "p<=q")
(use "LeH")
;; Proof finished.
;; (cp)
(save "RatSqrtNegPropAux")

;; RatSqrtNegProp
(set-goal "all q,a a<RatSquare(RatSqrt q a)+(1#2**q)")
(assume "q")
(cases)
(cases)
;; 4-6
(assume "p0" "p1")
(simp "RatSqrt0CompRule")
(bpe-ng)
(simp "RatSquare0RewRule")
(simp "RatPlus0CompRule")
(simp "IntTimes2CompRule")
(simp "IntTimes2CompRule")
(simp "IntPlus2CompRule")
(simp "RatLt0CompRule")
(simp "IntTimes2CompRule")
(simp "IntTimes2CompRule")
(simp "IntLt4CompRule")
(simp "PosTimesPlusDistrLeft")
;; 16-19
(simp (pf "p0*(PosSquare(p0*p1*2**(q+2))*2**q)=
           p0*2**q*PosSquare(p0*p1*2**(q+2))"))
(use "PosLtLeTrans" (pt "2**q*p1*
    PosSquare(PosMonMax([q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2)))
                       (PosLog(p0*(p0*p1*2**(q+2)))+1)+1)"))
;; 22-23
(simp (pf "p0*2**q*PosSquare(p0*p1*2**(q+2))=
           2**q*(p0*PosSquare(p0*p1*2**(q+2)))"))
(simp (pf "2**q*p1*PosSquare
           (PosMonMax([q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2)))
                     (PosLog(p0*(p0*p1*2**(q+2)))+1)+1)=
           2**q*(p1*PosSquare
           (PosMonMax([q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2)))
                     (PosLog(p0*(p0*p1*2**(q+2)))+1)+1))"))
;; 26,27
(use "PosLeLtMonTimes")
(use "Truth")
(use-with "RatSqrtNegPropAux" (pt "p0") (pt "p0*p1*2**(q+2)") (pt "p1")
 (pt "PosLog(p0*(p0*p1*2**(q+2)))+1") "?")
(use "PosLeLtTrans" (pt "p1*PosSquare(p0*(p0*p1*2**(q+2)))"))
;; 31,32
(simp "PosSquare0CompRule")
(simp "PosSquare0CompRule")
(ng)
(simp (pf "p0*p0*p1*2**(q+2)=1*(p0*p0*p1*2**(q+2))*1"))
(simp (pf "p1*p0*p0*p1*2**(q+2)*p0=p1*(p0*p0*p1*2**(q+2))*p0"))
;; 38,39
(use "PosLeMonTimes")
(use "PosLeMonTimes")
(auto)
;; 32
(use "PosLeLtMonTimes")
;; 44,45
(use "Truth")
;; 45
(use "PosLtMonSquare")
;; 46
(use "PosLtExpTwoSuccLog")
;; 27
(use "Truth")
;; 25
(simp "PosTimesAssoc")
(simp (pf "p0*2**q=2**q*p0"))
(use "Truth")
(use "PosTimesComm")
;; 23
(simp (pf "all p(PosSquare(p+1)=PosSquare p+(2*p+1))"))
;; 50,51
(simp "PosTimesPlusDistr")
(use "PosLeMonPlus")
(simp "PosTimesComm")
(simp "PosTimesAssoc")
(use "Truth")
(use "PosLeTrans" (pt "2**q*p1*(2* p0*(p0*p1*2**(q+2))+1)"))
(use "PosLeMonTimes")
;; 59,60
(use "Truth")
;; 60
(use "PosLeMonPlus")
(simp (pf "2*p0*(p0*p1*2**(q+2))=2*(p0*(p0*p1*2**(q+2)))"))
;; 63,64
(use "PosLeMonTimes")
(use "Truth")
(use "PosNotLtToLe")
(assume "LtH")
(inst-with "PosMonMaxProp"
 (pt "[q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2))")
 (pt "(PosLog(p0*(p0*p1*2**(q+2)))+1)") "?")
(bpe-ng)
(assert "p0*(p1*PosSquare
    (PosMonMax([q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2)))
              (PosLog(p0*(p0*p1*2**(q+2)))+1)))<p0*(p1*PosSquare
    (PosMonMax([q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2)))
              (PosLog(p0*(p0*p1*2**(q+2)))+1)))")
(use "PosLeLtTrans" (pt "p0*(p0*PosSquare(p0*p1*2**(q+2)))"))
(use "PosLeMonTimes")
(use "Truth")
(use 2)
(simp (pf "p0*(p0*PosSquare(p0*p1*2**(q+2)))=PosSquare(p0*(p0*p1*2**(q+2)))"))
(use "PosLtLeTrans"
 (pt "PosSquare(PosMonMax([q0]p1*PosSquare q0<=p0*PosSquare(p0*p1*2**(q+2)))
               (PosLog(p0*(p0*p1*2**(q+2)))+1))"))
(use "PosLtMonSquare")
(use "LtH")
(use "PosLeTrans"
(pt "1*(1* PosSquare(PosMonMax([q0]p1*PosSquare q0<=
           p0*PosSquare(p0*p1*2**(q+2)))(PosLog(p0*(p0*p1*2**(q+2)))+1)))"))
(use "Truth")
(use "PosLeMonTimes")
(use "Truth")
(use "PosLeMonTimes")
(use "Truth")
(use "Truth")
(ng #t)
(use "PosTimesCompat")
(use "PosTimesCompat")
(use "PosTimesCompat")
(use "PosEqTrans" (pt "(p0*p0)*(p0*p1*2**(q+2))"))
(use "Truth")
(use "PosEqTrans" (pt "p0*p0*(p1*2**(q+2)*p0)"))
(use "PosTimesCompat")
(use "Truth")
(simp "<-" "PosTimesAssoc")
(use "PosTimesComm")
(auto)
;; 69
(ng #t)
(simp (pf "p0*p0*p1*2**(q+2)*p0*p1*2**(q+2)=
          (p0*p0)*p1*(2**(q+2)*p0*p1*2**(q+2))"))
(use "PosLeTrans" (pt "1*p1*1"))
(use "Truth")
(use "PosLeMonTimes")
(use "PosLeMonTimes")
(auto)
;; 58
(simp "PosSquare0CompRule")
(use "PosLeTrans" (pt "2**q*p1*(2*p0*(p0*p1*2**(q+2))+2*p0*(p0*p1*2**(q+2)))"))
(use "PosLeMonTimes")
(use "Truth")
(use "PosLeMonPlus")
(auto)
(simp (pf "2*p0*(p0*p1*2**(q+2))+2*p0*(p0*p1*2**(q+2))=4*p0*(p0*p1*2**(q+2))"))
(simp (pf "2**q*p1=p1*2**q"))
(simp "<-" "PosTimesAssoc")
(simp "PosTimesComm")
(use "PosLeMonTimes")
(simp (pf "2**q*(4*p0*(p0*p1*2**(q+2)))=(2**q*4)*p0*(p0*p1*2**(q+2))"))
(simp (pf "2**q*4=2**(q+2)"))
(ng)
(simp "PosTimesComm")
(use "PosLeMonTimes")
(use "PosLeTrans" (pt "p0*1"))
(use "Truth")
(use "PosLeMonTimes")
(auto)
(simp (pf "4=2**2"))
(use "PosEqSym")
(use "PosExpPlus")
(auto)
(use "PosTimesComm")
(simp "<-" "PosTimesPlusDistrLeft")
(simp "<-" "PosTimesPlusDistrLeft")
(use "Truth")
;; 51
(assume "p")
(simp "PosSquare0CompRule")
(simp "PosSquare0CompRule")
(simp "PosTimesPlusDistr")
(simp "PosTimesPlusDistrLeft")
(simp (pf "2*p+1=1*p+(p+1)*1"))
(use "Truth")
(simp "PosTimesPlusDistrLeft")
(simp "PosPlusAssoc")
(simp (pf "2=1+1"))
(simp "PosTimesPlusDistrLeft")
(auto)
;; 21
(simp (pf "p0*2**q*PosSquare(p0*p1*2**(q+2))=
           p0*(2**q*PosSquare(p0*p1*2**(q+2)))"))
(use "PosTimesCompat")
(use "Truth")
(use "PosTimesComm")
(use "Truth")
;; 5
(search)
;; 6
(search)
;; Proof finished.
;; (cp)
(save "RatSqrtNegProp")

;; RatSqrtMaxNegProp
(set-goal "all q,a(0 max a<RatSquare(RatSqrt q a)+(1#2**q))")
(assume "q")
(cases)
(cases)
;; 4-6
(assume "p0" "p1")
(simprat "RatMaxEq2")
(use "RatSqrtNegProp")
(use "Truth")
;; 5
(search)
;; 6
(search)
;; Proof finished.
;; (cp)
(save "RatSqrtMaxNegProp")

;; RatAbsSqrtMaxProp
(set-goal "all q,a abs(0 max a+ ~(RatSquare(RatSqrt q a)))<(1#2**q)")
(assume "q" "a")
(simp "RatEqAbsMinus")
(use "RatLtLeTrans"
 (pt "RatSquare(RatSqrt q a)+(1#2**q)+ ~(RatSquare(RatSqrt q a))"))
(use "RatLtMonPlus1")
(use "RatSqrtMaxNegProp")
(use "Truth")
(simp "RatPlusComm")
(simp "RatPlusAssoc")
(simprat (pf "~(RatSquare(RatSqrt q a))+RatSquare(RatSqrt q a)==0"))
(use "Truth")
(use "Truth")
(use "RatSqrtMaxProp")
;; Proof finished.
;; (cp)
(save "RatAbsSqrtMaxProp")

;; Definition of RealSqrt
(add-program-constant "RealSqrt" (py "rea=>rea"))
(add-computation-rules
 "RealSqrt(RealConstr as M)"
 "RealConstr([n]RatSqrt(NatToPos(2*n+2))(as(M(NatToPos(2*n+2)))))PosToNat")

(set-totality-goal "RealSqrt")
(fold-alltotal)
(cases)
(assume "as" "M")
(use "TotalVar")
;; Proof finished.
;; (cp)
(save-totality)

;; RealSqrtReal
(set-goal "all x(Real x -> Real(RealSqrt x))")
(assume "x")
(elim)
(cases)
(assume "as" "M" "CH" "MH")
(inst-with-to "CauchyElim" (pt "as") (pt "M") "CH" "CauchyH")
(drop "CH")
(inst-with-to "MonElim" (pt "M") "MH" "MonH")
(drop "MH")
(intro 0)
(intro 0)
(simp "RealSqrt0CompRule")
(simp "RealMod0CompRule")
(simp "RealSeq0CompRule")
(bpe-ng)
(assume "p" "n" "m" "nBd" "mBd")
(use "RatLeMonSquareInv")
(use "Truth")
(use "Truth")
(simp (pf "RatSquare(1#2**p)=(1#2**(2*p))"))
(use "RatLeTrans"
 (pt "abs(RatSquare(RatSqrt(NatToPos(2*n+2))(as(M(NatToPos(2*n+2)))))+ 
          ~(RatSquare( RatSqrt(NatToPos(2*m+2))(as(M(NatToPos(2*m+2)))))))"))
(use "RatLeAbsSquare")
(use "RatSqrtNonNeg")
(use "RatSqrtNonNeg")
(use "RatLeTrans"
     (pt "abs(RatSquare(RatSqrt(NatToPos(2*n+2))(as(M(NatToPos(2*n+2)))))+
          ~(0 max as(M(NatToPos(2*n+2)))))+
          abs( (0 max as(M(NatToPos(2*n+2))))+
          ~(RatSquare(RatSqrt(NatToPos(2*m+2))(as(M(NatToPos(2*m+2)))))))"))
(use "RatLeAbsMinus")
(use "RatLeTrans" (pt "(1#2**(NatToPos(2*n+2)))+
     abs(0 max as(M(NatToPos(2*n+2)))+ 
         ~(RatSquare(RatSqrt(NatToPos(2*m+2))(as(M(NatToPos(2*m+2)))))))"))
(use "RatLeMonPlus")
(simp "RatAbsPlusUMinus")
(use "RatLtToLe")
(use "RatAbsSqrtMaxProp")
(use "Truth")
(use "RatLeTrans"
     (pt "(1#2**NatToPos(2*n+2))+(abs(0 max as(M(NatToPos(2*n+2)))+
          ~(0 max as(M(NatToPos(2*m+2)))))+ 
          abs((0 max as(M(NatToPos(2*m+2))))+
          ~(RatSquare(RatSqrt(NatToPos(2*m+2))(as(M(NatToPos(2*m+2))))))))"))
(use "RatLeMonPlus")
(use "Truth")
(use "RatLeAbsMinus")
(use "RatLeTrans"
 (pt "(1#2**NatToPos(2*n+2))+((1#2**(2*p+2))+(1#2**NatToPos(2*m+2)))"))
(use "RatLeMonPlus")
(use "Truth")
(use "RatLeMonPlus")
(use "RatLeTrans" (pt "abs(as(M(NatToPos(2*n+2)))+ ~(as(M(NatToPos(2*m+2)))))"))
(use "RatAbsMaxMinus")
(use "CauchyH")
(use "MonH")
(simp "<-" "PosToNatLe")
(simp "PosToNatToPosId")
(simp "PosToNatPlus")
(simp "PosToNatTimes")
(use "NatLeMonPlus")
(use "NatLeMonTimes")
(use "Truth")
(use "nBd")
(use "Truth")
(use "Truth")
(use "MonH")
(simp "<-" "PosToNatLe")
(simp "PosToNatToPosId")
(simp "PosToNatPlus")
(simp "PosToNatTimes")
(use "NatLeMonPlus")
(use "NatLeMonTimes")
(use "Truth")
(use "mBd")
(use "Truth")
(use "Truth")
(use "RatLtToLe")
(use "RatAbsSqrtMaxProp")
(use "RatLeTrans" (pt "(1#2**(2*p+2))+((1#2**(2*p+2))+(1#2**(2*p+2)))"))
(use "RatLeMonPlus")
(simp "RatLe0CompRule")
(simp "IntTimes2RewRule")
(simp "IntTimes2RewRule")
(simp "IntLe4CompRule")
(use "PosLeMonPosExpPos")
(simp "<-" "PosToNatLe")
(simp "PosToNatToPosId")
(simp "PosToNatPlus")
(simp "PosToNatTimes")
(use "NatLeMonPlus")
(use "NatLeMonTimes")
(use "Truth")
(use "nBd")
(use "Truth")
(use "Truth")
(use "RatLeMonPlus")
(use "Truth")
(simp "RatLe0CompRule")
(simp "IntTimes2RewRule")
(simp "IntTimes2RewRule")
(simp "IntLe4CompRule")
(use "PosLeMonPosExpPos")
(simp "<-" "PosToNatLe")
(simp "PosToNatToPosId")
(simp "PosToNatPlus")
(simp "PosToNatTimes")
(use "NatLeMonPlus")
(use "NatLeMonTimes")
(use "Truth")
(use "mBd")
(use "Truth")
(use "Truth")
(simp "RatLeTrans"
 (pt "((1#2**(2*p+2))+((1#2**(2*p+2))+(1#2**(2*p+2))))+(1#2**(2*p+2))"))
(use "Truth")
(simprat (pf "(1#2**(2*p+2))==(1#4)*(1#2**(2*p))"))
(simprat "<-" "RatTimesPlusDistrLeft")
(simprat "<-" "RatTimesPlusDistrLeft")
(simprat "<-" "RatTimesPlusDistrLeft")
(use "Truth")
(simp "RatTimes0CompRule")
(simp "IntTimes2RewRule")
(simp (pf "4=2**2"))
(simp "PosPlusComm")
(simp "PosExpPlus")
(use "Truth")
(use "Truth")
(use "Truth")
(simp "RatSquare0CompRule")
(simp "RatTimes0CompRule")
(simp "IntTimes2RewRule")
(simp (pf "2*p=p+p"))
(simp "PosExpPlus")
(use "Truth")
(simp (pf "2=1+1"))
(simp "PosTimesPlusDistrLeft")
(use "Truth")
(use "Truth")
;; 13
(ng)
(intro 0)
(assume "p" "q" "p<=q")
(simp "PosToNatLe")
(use "p<=q")
;; Proof finished.
;; (cp)
(save "RealSqrtReal")

;; RealZeroLeSSqrt
(set-goal "all x 0<+=RealSqrt x")
(cases)
(assume "as" "M")
(use "RealLeSIntro")
(assume "n")
(simp "RealSqrt0CompRule")
(simp "RealSeq0CompRule")
(simp "RealSeq0CompRule")
(use "RatSqrtNonNeg")
;; Proof finished.
;; (cp)
(save "RealZeroLeSSqrt")

;; RealSqrtProp
(set-goal "all x(Real x -> 0 max x===(RealSqrt x)*(RealSqrt x))")
(cases)
(assume "as" "M" "Rx")
(inst-with-to "RealSqrtReal" (pt "RealConstr as M") "Rx" "RSqrt")
(use "RealEqChar2")
(autoreal)
(simp "RealSqrt0CompRule")
(simp "RealTimes0CompRule")
(assume "p")
(intro 0 (pt "M(p+1)max(p+1)"))
(assume "n" "nBd")
(assert "p+1<=NatToPos(2*n+2)")
 (simp "<-" "PosToNatLe")
 (simp "PosToNatToPosId")
 (use "NatLeTrans" (pt "M(p+1)max(p+1)"))
 (use "NatMaxUB2")
 (use "NatLeTrans" (pt "n"))
 (use "nBd")
 (simp (pf "2*n=n+n"))
 (simp "<-" "NatPlusAssoc")
 (simp "NatLeTrans" (pt "n+Zero"))
 (use "Truth")
 (use "NatLeMonPlus")
 (auto)
;; Assertion proved
(assume "LeH")
(bpe-ng)
(simp "RealSeq0CompRule")
(simp "RealMax0CompRule")
(simp "RealSeq0CompRule")
(bpe-ng)
(use "RatLeTrans"
     (pt "abs(0 max as n+ ~(0 max as(M(NatToPos(2*n+2)))))+
          abs(0 max as(M(NatToPos(2*n+2)))+
              ~(RatSqrt(NatToPos(2*n+2))
                       (as(M(NatToPos(2*n+2))))*
                       RatSqrt(NatToPos(2*n+2))(as(M(NatToPos(2*n+2))))))"))
(use "RatLeAbsMinus")
(simprat (pf "(1#2**p)==(1#2**(p+1))+(1#2**(p+1))"))
(use "RatLeMonPlus")
(use "RatLeTrans" (pt "abs(as n+ ~(as(M(NatToPos(2*n+2)))))"))
(use "RatAbsMaxMinus")
(use "CauchyElim" (pt "M"))
(use-with "RealToCauchy" (pt "RealConstr as M") "Rx")
(use "NatLeTrans" (pt "M(p+1)max(p+1)"))
(use "NatMaxUB1")
(use "nBd")
(use "MonElim")
(use-with "RealToMon" (pt "RealConstr as M") "Rx")
(use "LeH")
;; 42
(use "RatLeTrans" (pt "1#2**NatToPos(2*n+2)"))
(use "RatLtToLe")
(use-with "RatAbsSqrtMaxProp"
 (pt "NatToPos(2*n+2)") (pt "as(M(NatToPos(2*n+2)))"))
(simp "RatLe0CompRule")
(simp "IntTimes2RewRule")
(simp "IntTimes2RewRule")
(simp "IntLe4CompRule")
(use "PosLeMonExp")
(use "Truth")
(use "LeH")
;; 40
(simp (pf "p+1=PosS p"))
(simprat "RatPlusHalfExpPosS")
(use "Truth")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealSqrtProp")

;; RealSqrtCompat
(set-goal "all x,y(x===y -> RealSqrt x===RealSqrt y)")
(assume "x" "y" "EqH")
(assert "Real(RealSqrt x)")
(use "RealSqrtReal")
(realproof)
(assume "RRtx")
(assert "Real(RealSqrt y)")
(use "RealSqrtReal")
(realproof)
(assume "RRty")
(use "RealEqSquareCancel")
(auto)
(use "RealZeroLeSSqrt")
(use "RealZeroLeSSqrt")
(simpreal "<-" "RealSqrtProp")
(simpreal "<-" "RealSqrtProp")
(simpreal "EqH")
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSqrtCompat")

;; RealSqrtBoundMaxOne
(set-goal "all x(Real x -> RealSqrt x<<=x max 1)")
(assume "x" "Rx")
(use "RealLeSquareCancel")
(use "RealSqrtReal")
(autoreal)
(use "RealZeroLeSSqrt")
(cases (pt "x"))
(assume "as" "M" "xEq")
(use "RealLeSIntro")
(assume "n")
(ng)
(use "RatLeTrans" (pt "1"))
(use "Truth")
(use "RatMaxUB2")
(simpreal "<-" "RealSqrtProp")
(simpreal (pf "1===RealMax 0 1"))
(simpreal "RealMaxComm")
(simpreal "RealMaxAssoc")
(use "RealLeTrans" (pt "(x max 0)*1"))
(simpreal "RealTimesOne")
(use "RealLeRefl")
(autoreal)
(use "RealLeMonTimesTwo")
(use "RealMaxUB2")
(autoreal)
(use "RatLeToRealLe")
(use "Truth")
(use "RealMaxUB1")
(autoreal)
(use "RealMaxUB2")
(autoreal)
(use "RealEqRefl")
(autoreal)
;; Proof finished.
;; (cp)
(save "RealSqrtBoundMaxOne")

;; RealPosIntToPosIntSqrt
(set-goal "all x(
 Real x -> all k(RealPosInt x k -> exl j RealPosInt(RealSqrt x)j))")
(assume "x" "Rx" "k" "kH")
(inst-with-to "RealSqrtReal" (pt "x") "Rx" "RSqrt")
(inst-with-to "IntToEvenOrOdd" (pt "k+1") "Disj")
(elim "Disj")
(elim)
(assume "i" "iProp")
(intro 0 (pt "i+1"))
(use "RealLeToPosInt")
(realproof)
(use "RealLeSquareCancel")
(autoreal)
(use "RealLeSIntro")
(search)
(use "RealZeroLeSSqrt")
(simpreal "<-" "RealSqrtProp")
(simpreal "<-" "RatTimesRealTimes")
(use "RealLeTrans" (pt "x"))
(simpreal (pf "2** ~i*2** ~i===2**(~(2*i))"))
(simp 6)
(use "RealPosIntToLe")
(use 1)
(use 2)
(use "RatEqvToRealEq")
(simp (pf " ~(2*i)= ~i+ ~i"))
(simprat "<-" "RatExpPlus")
(use "Truth")
(use "Truth")
(simp (pf "2=IntPlus 1 1"))
(simp "<-" "IntTimes5RewRule")
(simp "IntUMinus1RewRule")
(simp "IntTimesPlusDistrLeft")
(simp "IntTimes5RewRule")
(use "Truth")
(use "Truth")
(use "RealMaxUB2")
(autoreal)
;; ?_6
(elim)
(assume "i" 6)
(intro 0 (pt "i+2"))
(simp (pf "i+2 = i+1 +1"))
(use-with "RealLeToPosInt" (pt "RealSqrt x") 3 (pt "i+1") "?")
(use "RealLeSquareCancel")
(autoreal)
(use "RealLeSIntro")
(search)
(use "RealZeroLeSSqrt")
(simpreal "<-" "RealSqrtProp")
(simpreal "<-" "RatTimesRealTimes")
(use "RealLeTrans" (pt "x"))
(simpreal (pf "2** ~(i+1)*2** ~(i+1)===2**(~(2*(i+1)))"))
(use "RealLeTrans" (pt "2** ~(k+1)"))
(use "RatLeToRealLe")
(use "RatLeMonExpInt")
(use "Truth")
(simp "IntTimesPlusDistr")
(simp "IntLe5RewRule")
(simp "<-" 6)
(use "Truth")
(use "RealPosIntToLe")
(use 1)
(use 2)
(use "RatEqvToRealEq")
(simp (pf " ~(2*(i+1))= ~(i+1)+ ~(i+1)"))
(simprat "<-" "RatExpPlus")
(use "Truth")
(use "Truth")
(simp (pf "2=IntPlus 1 1"))
(simp "<-" "IntTimes5RewRule")
(simp "IntUMinus1RewRule")
(simp "IntTimesPlusDistrLeft")
(simp "IntTimes5RewRule")
(use "Truth")
(use "Truth")
(use "RealMaxUB2")
(autoreal)
(simp "<-" "IntPlusAssoc")
(use "Truth")
;; Proof finished.
;; (cp)
(save "RealPosIntToPosIntSqrt")

