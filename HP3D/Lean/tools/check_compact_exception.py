"""Compare the two exception cubics and all auxiliary identities to their exact minima."""
from check_compact_paired import check
from lean_exception import MINIMA

if __name__ == "__main__":
    for label,low in zip("AB",MINIMA,strict=True):
        check(label,low,family="Narrow",support="Except",n=20,first=44,width=152,bits=144)
